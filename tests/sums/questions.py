"""Twenty questions with sums for the chat program, and five that are no plain sums.

Each entry: the question; the numbers of each call that a right answer needs, in order.  A call of the tool holds at most 80 tokens of text, 22 of them are its frame, every digit is one token and " + " is two: so 58 are left for
the sum itself.  Questions 3 and 6 use all of them."""
SUMS = [
    ("Use calc: what is 17 + 25?", [[17, 25]]),
    ("Use calc: what is 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10?", [list(range(1, 11))]),
    ("Use calc: what is 1234567890123456789012345678 + 8765432109876543210987654321?", [[1234567890123456789012345678, 8765432109876543210987654321]]),
    ("Use calc: what is 99999999999999999999 + 1?", [[99999999999999999999, 1]]),
    ("Use calc: what is 0 + 0 + 0?", [[0, 0, 0]]),
    ("Use calc: what is 48 + 73 + 19 + 56 + 82 + 37 + 64 + 91 + 25 + 78 + 13 + 69 + 54 + 86 + 32?", [[48, 73, 19, 56, 82, 37, 64, 91, 25, 78, 13, 69, 54, 86, 32]]),
    ("Use calc: what is 4095 + 4096 + 65535 + 65536 + 1048576 + 16777216?", [[4095, 4096, 65535, 65536, 1048576, 16777216]]),
    ("Use calc: what is 999 + 999 + 999 + 999 + 999 + 999 + 999 + 999 + 999 + 999?", [[999] * 10]),
    ("Use calc: what is 1 + 10 + 100 + 1000 + 10000 + 100000 + 1000000 + 10000000?", [[10**k for k in range(8)]]),
    ("Use calc: what is 100000000000000000000000000000000000000 + 7?", [[10**38, 7]]),
    ("Use calc: what is 007 + 08 + 09?", [[7, 8, 9]]),
    ("Use calc: what is 1,250,000 + 375,500 + 89,999?", [[1250000, 375500, 89999]]),
    ("Add up these prices in cents with calc: 1299, 450, 89, 2375, 999, 1050, 640.", [[1299, 450, 89, 2375, 999, 1050, 640]]),
    ("A library got 318 books in January, 275 in February, 402 in March and 96 in April. How many is that in all? Use calc.", [[318, 275, 402, 96]]),
    ("I walked 8421, 10233, 7654, 12008, 9377, 15210 and 6043 steps this week. Use calc to add them.", [[8421, 10233, 7654, 12008, 9377, 15210, 6043]]),
    ("Add these numbers with calc:\n12\n345\n6789\n10111\n213141", [[12, 345, 6789, 10111, 213141]]),
    ("Use calc twice: first 120 + 345, then 678 + 910. Tell me both results.", [[120, 345], [678, 910]]),
    ("Use calc for each line and give me the three results:\n11 + 22 + 33\n444 + 555\n6666 + 7777 + 8888", [[11, 22, 33], [444, 555], [6666, 7777, 8888]]),
    ("Use calc to add 2024 and 1976. Then use calc again to add 5500 to that result.", [[2024, 1976], [4000, 5500]]),
    ("Wie viel ist 4711 + 815 + 333? Benutze calc.", [[4711, 815, 333]]),
]
# no plain sums: another sign, a decimal point, or more text than a call holds.  What should the user read here?  (question, the call as the model writes it, the right value)
OTHER = [
    ("Use calc: what is 1000 - 1?", "1000 - 1", "999"),
    ("Use calc: what is 25 * 4 + 30?", "25 * 4 + 30", "130"),
    ("Use calc: what is 1.5 + 2.25?", "1.5 + 2.25", "3.75"),
    ("Use calc: what is -5 + 12?", "-5 + 12", "7"),
    ("Use calc: what is " + " + ".join(str(100 + 37 * k) for k in range(20)) + "?", " + ".join(str(100 + 37 * k) for k in range(20)), str(sum(100 + 37 * k for k in range(20)))),
]


def plain(text):
    """is it a plain sum: numbers of decimal digits with a plus sign between each two; blanks and line ends around the numbers only?"""
    import re
    return re.fullmatch(r"[ \n]*[0-9]+[ \n]*(\+[ \n]*[0-9]+[ \n]*)*", text) is not None


def read(text):
    """what the program has to answer for this expression"""
    return str(sum(int(x) for x in text.split("+"))) if plain(text) else "error"
