import TallyTest.Traced

/-! Numbers that need more than 64 bits, and 64-bit types (issue 9). -/

def fib (n a b : Nat) : Nat := if n = 0 then a else fib (n - 1) b (a + b)
traced theorem fib_ok : fib 3000 0 1 % 1000000007 = 885303321 := by tally
def grow (n a : Nat) : Nat := if n = 0 then a else grow (n - 1) (2 * a)
traced theorem grow_62 : grow 62 1 = 4611686018427387904 := by tally
traced theorem grow_64 : grow 64 1 = 18446744073709551616 := by tally
traced theorem grow_1000 : grow 1000 1 = 2 ^ 1000 := by tally
def fnv (n : Nat) (h : UInt64) : UInt64 := if n = 0 then h else fnv (n - 1) ((h ^^^ UInt64.ofNat (n % 256)) * 1099511628211)
traced theorem fnv_ok : fnv 100 14695981039346656037 = 17008759435715788789 := by tally
def rot (n : Nat) (h : BitVec 64) : BitVec 64 := if n = 0 then h else rot (n - 1) (h * 6364136223846793005 + (h >>> 33 ||| h <<< 31))
traced theorem rot_ok : rot 1000 1 = 0x6b186bc09623af2f#64 := by tally
def fact (n : Nat) : Nat := if n = 0 then 1 else n * fact (n - 1)
traced theorem fact_25 : fact 25 = 15511210043330985984000000 := by tally
