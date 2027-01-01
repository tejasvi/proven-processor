"""Can `torch.multinomial` draw a token whose probability is exactly 0?  On a processor PyTorch divides the probabilities by random numbers of an exponential distribution and takes the greatest quotient; its source says that such a number
can be 0 with a chance of 2^-53 (Distributions.cpp: "there may be some risk to get invalid output on CPU").  Then 0 / 0 is no number, and argmax takes it.  Here the state of the random generator is set so that the sixth number comes out
as 0; every state that is not all zeros belongs to the generator's one long cycle, so this state can occur.   usage: python3 draw_zero.py [TOKENS]"""
import sys
import numpy as np
import torch
V, J = int(sys.argv[1]) if len(sys.argv) > 1 else 478656, 5
g = torch.Generator()
g.manual_seed(1)
torch.empty(5).exponential_(1, generator=g)                    # the generator has made its first block of 624 words
b = g.get_state().numpy().copy()
w = b[:5056].view(np.uint8)
head = w[:24].view(np.uint8)
left, nxt = int(w[8:12].view(np.int32)[0]), int(w[16:24].view(np.uint64)[0])
st = w[24:24 + 624 * 8].view(np.uint64)
print("words left", left, "next", nxt)
st[nxt + 2 * J] = 0; st[nxt + 2 * J + 1] = 0                     # the two words of the number for token J
h = torch.Generator(); h.set_state(torch.from_numpy(b))
q = torch.empty(V).exponential_(1, generator=h)
print("random numbers that are 0:", (q == 0).nonzero().flatten().tolist(), "; least of the others", float(q[q > 0].min()))
p = torch.zeros(1, V); p[0, V - 9] = 1.0                       # only this token has a probability
h.set_state(torch.from_numpy(b))
t = int(torch.multinomial(p, 1, generator=h))
print("token with probability 1:", V - 9, "; drawn:", t, "; its probability:", float(p[0, t]))
print("chance in one draw with", V, "tokens:", (V - 1) * 2.0 ** -53)
