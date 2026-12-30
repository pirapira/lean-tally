import TallyTest.Traced

/-! Mutual tail recursion, `gcd`, `log2` and powers (issue 10). `Reject.lean` has the tests with wrong tables. -/

mutual
def pingF (n a : Nat) : Nat := if n = 0 then a else pongF (n - 1) (a + n)
def pongF (n a : Nat) : Nat := if n = 0 then a + 1 else pingF (n / 2) (2 * a)
end
traced theorem mutual_ok : pingF 1000 0 = 682124 := by tally
def gcds (n a : Nat) : Nat := if n = 0 then a else gcds (n - 1) (a + Nat.gcd n 360)
traced theorem gcd_ok : gcds 100 0 = 906 := by tally
traced theorem gcd_big : Nat.gcd 4807526976 2971215073 = 1 := by tally
def logs (n a : Nat) : Nat := if n = 0 then a else logs (n - 1) (a + Nat.log2 n + 2 ^ (n % 5) + 3 ^ (n % 4) + (1 <<< (n % 7)) + (n * n) >>> (n % 6))
traced theorem log_ok : logs 100 0 = 112557 := by tally
