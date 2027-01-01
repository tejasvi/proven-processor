"""And-inverter graph with a lazy CNF for an incremental SAT solver.

A literal is 2 * node + sign; node 0 is the constant, so 0 = false and 1 = true.
"""


class Aig:
    def __init__(self, solver="cadical195"):
        from pysat.solvers import Solver  # only here: programs without solver questions need no solver

        self.l, self.r, self.h, self.name = [0], [0], {}, {}
        self.cnf = {0: 1}
        self.nv = 1
        self.sat = Solver(name=solver)
        self.sat.add_clause([-1])  # node 0 is false
        self.solver_name = solver
        self.calls = 0

    def var(self, name):
        self.l.append(-1)
        self.r.append(-1)
        n = len(self.l) - 1
        self.name[n] = name
        return 2 * n

    def vars(self, name, n):
        return [self.var(f"{name}[{i}]") for i in range(n)]

    def and_(self, a, b):
        if a > b:
            a, b = b, a
        if a == 0 or a ^ b == 1:
            return 0
        if a == 1 or a == b:
            return b
        k = (a, b)
        x = self.h.get(k)
        if x is not None:
            return x
        # one-level look inside: absorb, contradict, substitute
        for p, q in ((a, b), (b, a)):
            n = q >> 1
            if self.l[n] > 0:
                u, v = self.l[n], self.r[n]
                if not q & 1:
                    if p == u or p == v:
                        return q
                    if p ^ u == 1 or p ^ v == 1:
                        return 0
                else:
                    if p ^ u == 1 or p ^ v == 1:
                        return p
                    if p == u:
                        return self.and_(p, v ^ 1)
                    if p == v:
                        return self.and_(p, u ^ 1)
        if not a & 1 and not b & 1 and self.l[a >> 1] > 0 and self.l[b >> 1] > 0:
            u, v, w, x = self.l[a >> 1], self.r[a >> 1], self.l[b >> 1], self.r[b >> 1]
            if u ^ w == 1 or u ^ x == 1 or v ^ w == 1 or v ^ x == 1:
                return 0
        self.l.append(a)
        self.r.append(b)
        n = 2 * (len(self.l) - 1)
        self.h[k] = n
        return n

    def or_(self, a, b):
        return self.and_(a ^ 1, b ^ 1) ^ 1

    def ite(self, c, t, e):
        if t == e:
            return t
        if c == 1:
            return t
        if c == 0:
            return e
        if t == 1:
            return self.or_(c, e)
        if t == 0:
            return self.and_(c ^ 1, e)
        if e == 0:
            return self.and_(c, t)
        if e == 1:
            return self.or_(c ^ 1, t)
        return self.or_(self.and_(c, t), self.and_(c ^ 1, e))

    def xor(self, a, b):
        return self.ite(a, b ^ 1, b)

    def eq(self, a, b):
        return self.xor(a, b) ^ 1

    def all_(self, xs):
        xs = list(xs)
        while len(xs) > 1:
            xs = [self.and_(xs[i], xs[i + 1]) if i + 1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
        return xs[0] if xs else 1

    def any_(self, xs):
        return self.all_([x ^ 1 for x in xs]) ^ 1

    # ---------------------------------------------------------------- integers as lists of bits, least significant first
    def add(self, a, b, c=0):
        out = []
        for x, y in zip(a, b):
            t = self.xor(x, y)
            out.append(self.xor(t, c))
            c = self.or_(self.and_(x, y), self.and_(t, c))
        return out, c

    def const(self, v, n):
        return [v >> i & 1 for i in range(n)]

    def mux(self, c, t, e):
        return [self.ite(c, x, y) for x, y in zip(t, e)]

    def ult(self, a, b):
        """a < b, unsigned."""
        lt = 0
        for x, y in zip(a, b):
            lt = self.ite(self.xor(x, y), y, lt)
        return lt

    def equal(self, a, b):
        return self.all_([self.eq(x, y) for x, y in zip(a, b)])

    # ---------------------------------------------------------------- SAT
    def cone(self, lits):
        seen, stack, order = set(), [x >> 1 for x in lits], []
        while stack:
            n = stack.pop()
            if n < 0:
                order.append(~n)
                continue
            if n in seen:
                continue
            seen.add(n)
            stack.append(~n)
            if self.l[n] > 0:
                stack.append(self.l[n] >> 1)
                stack.append(self.r[n] >> 1)
        return order

    def lit(self, a):
        """The solver's literal of an AIG literal (its clauses are added when first needed)."""
        n = a >> 1
        if n not in self.cnf:
            stack = [n]
            while stack:
                m = stack[-1]
                if m in self.cnf:
                    stack.pop()
                    continue
                if self.l[m] < 0:
                    self.nv += 1
                    self.cnf[m] = self.nv
                    stack.pop()
                    continue
                p, q = self.l[m] >> 1, self.r[m] >> 1
                need = [x for x in (p, q) if x not in self.cnf]
                if need:
                    stack += need
                    continue
                self.nv += 1
                v = self.cnf[m] = self.nv
                x = self.cnf[p] * (-1 if self.l[m] & 1 else 1)
                y = self.cnf[q] * (-1 if self.r[m] & 1 else 1)
                self.sat.add_clause([-v, x])
                self.sat.add_clause([-v, y])
                self.sat.add_clause([v, -x, -y])
                stack.pop()
        return self.cnf[n] * (-1 if a & 1 else 1)

    def satisfiable(self, *lits):
        """None if no input makes all the literals true, else the inputs {name: 0/1}."""
        if any(x == 0 for x in lits):
            return None
        ass = [self.lit(x) for x in lits if x != 1]
        self.calls += 1
        if not self.sat.solve(assumptions=ass):
            return None
        m = set(self.sat.get_model())
        return {nm: int(self.cnf[n] in m) for n, nm in self.name.items() if n in self.cnf}

    def evaluate(self, lits, inputs):
        """Values of literals for concrete inputs {name: 0/1} (missing inputs are 0)."""
        val = {0: 0}
        for n in self.cone(lits):
            if n and self.l[n] < 0:
                val[n] = inputs.get(self.name[n], 0)
            elif n:
                val[n] = (val[self.l[n] >> 1] ^ self.l[n] & 1) & (val[self.r[n] >> 1] ^ self.r[n] & 1)
        return [val[x >> 1] ^ x & 1 for x in lits]

    def dimacs(self, goal, path, comment=""):
        """Write 'some literal of goal is true' as a CNF file; unsatisfiable means: none can be true."""
        order = self.cone(goal)
        ix = {n: i + 1 for i, n in enumerate(order)}
        cl = []
        f = lambda a: ix[a >> 1] * (-1 if a & 1 else 1)
        for n in order:
            if n == 0:
                cl.append(f"{-ix[0]} 0")
            elif self.l[n] > 0:
                v, x, y = ix[n], f(self.l[n]), f(self.r[n])
                cl += [f"{-v} {x} 0", f"{-v} {y} 0", f"{v} {-x} {-y} 0"]
        cl.append(" ".join(str(f(a)) for a in goal) + " 0")
        with open(path, "w") as fh:
            fh.write((f"c {comment}\n" if comment else "") + f"p cnf {len(order)} {len(cl)}\n" + "\n".join(cl) + "\n")
