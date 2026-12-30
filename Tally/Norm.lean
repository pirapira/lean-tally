/-!
# Rewriting bodies to nested `if`

Each lemma puts one construct that can stand around a tail call into the form `if c then … else …`,
where `c` is a normalized condition.
-/
namespace Tally

variable {α : Type} {c c' : Prop} {b : Bool}

theorem ite_norm [Decidable c] [Decidable c'] {x x' y y' : α} (hc : c = c') (hx : x = x') (hy : y = y') :
    (if c then x else y) = if c' then x' else y' := by
  subst hc hx hy; congr

theorem cond_norm [Decidable c'] {x x' y y' : α} (hc : (b = true) = c') (hx : x = x') (hy : y = y') :
    (bif b then x else y) = if c' then x' else y' := by
  subst hc hx hy; cases b <;> simp

theorem and_norm [Decidable c'] {t t' : Bool} (hc : (b = true) = c') (ht : t = t') :
    (b && t) = if c' then t' else false := by
  subst hc ht; cases b <;> simp

theorem or_norm [Decidable c'] {t t' : Bool} (hc : (b = true) = c') (ht : t = t') :
    (b || t) = if c' then true else t' := by
  subst hc ht; cases b <;> simp

theorem and_norm_left [Decidable c'] {t t' : Bool} (hc : (b = true) = c') (ht : t = t') :
    (t && b) = if c' then t' else false := by
  subst hc ht; cases b <;> simp

theorem or_norm_left [Decidable c'] {t t' : Bool} (hc : (b = true) = c') (ht : t = t') :
    (t || b) = if c' then true else t' := by
  subst hc ht; cases b <;> simp

end Tally
