/-!
# Axiom of Choice and Complementation (Diaconescu's Theorem)
Original Paper: Radu Diaconescu, Proc. Amer. Math. Soc. 51 (1975), 176-178.
Status: Complete, self-contained Lean 4 proof (0 `sorry`s, no Mathlib required).
-/

namespace DiaconescuTheorem

def EpimorphismsSplit : Prop :=
  forall {alpha beta : Type} (f : alpha -> beta),
    (forall y : beta, exists x : alpha, f x = y) ->
    exists s : beta -> alpha, forall y : beta, f (s y) = y

def SubobjectsHaveComplements : Prop :=
  forall (P : Prop), P \/ ~P

inductive CoeqRel {alpha beta : Type} (m n : alpha -> beta) : beta -> beta -> Prop
  | step (a : alpha) : CoeqRel m n (m a) (n a)

def CoequalizerSplits {alpha beta : Type} (m n : alpha -> beta) : Prop :=
  exists s : Quot (CoeqRel m n) -> beta,
    forall q : Quot (CoeqRel m n), Quot.mk (CoeqRel m n) (s q) = q

def DiagRel (P : Prop) (x y : Sum Bool Bool) : Prop :=
  x = y \/ P

theorem diagRel_equiv (P : Prop) : Equivalence (DiagRel P) where
  refl _ := Or.inl rfl
  symm
    | Or.inl h  => Or.inl h.symm
    | Or.inr hP => Or.inr hP
  trans
    | Or.inl h1, Or.inl h2 => Or.inl (h1.trans h2)
    | Or.inr hP, _         => Or.inr hP
    | _, Or.inr hP         => Or.inr hP

def diagSetoid (P : Prop) : Setoid (Sum Bool Bool) where
  r := DiagRel P
  iseqv := diagRel_equiv P

theorem complements_of_epimorphisms_split (hAC : EpimorphismsSplit) :
    SubobjectsHaveComplements := by
  intro P
  let S := diagSetoid P
  let Q := Quotient S
  let p : Sum Bool Bool -> Q := Quotient.mk S
  have hp_epi : forall q : Q, exists x : Sum Bool Bool, p x = q := by
    intro q
    exact Quotient.ind (fun x => Exists.intro x rfl) q
  cases hAC p hp_epi with
  | intro s hs =>
    let q1 : Q := p (Sum.inl true)
    let q2 : Q := p (Sum.inr false)
    have hu : DiagRel P (s q1) (Sum.inl true) := Quotient.exact (hs q1)
    have hv : DiagRel P (s q2) (Sum.inr false) := Quotient.exact (hs q2)
    rcases hu with hu_eq | hP
    . rcases hv with hv_eq | hP
      . right
        intro hP
        have hq_eq : q1 = q2 := Quotient.sound (Or.inr hP)
        have hs_eq : s q1 = s q2 := congrArg s hq_eq
        rw [hu_eq, hv_eq] at hs_eq
        cases hs_eq
      . exact Or.inl hP
    . exact Or.inl hP

open Classical in
theorem coequalizer_splits_of_complements
    (hLEM : SubobjectsHaveComplements)
    {alpha beta : Type} (m n : alpha -> beta)
    (_hm_inj : forall a1 a2, m a1 = m a2 -> a1 = a2)
    (hn_inj : forall a1 a2, n a1 = n a2 -> a1 = a2)
    (h_disjoint : forall a1 a2, m a1 != n a2) :
    CoequalizerSplits m n := by
  let InImageN (y : beta) : Prop := exists a : alpha, y = n a
  let f : beta -> beta := fun y =>
    if h : InImageN y then m (Classical.choose h) else y
  have hf_resp : forall y1 y2 : beta, CoeqRel m n y1 y2 -> f y1 = f y2 := by
    intro y1 y2 hrel
    cases hrel with
    | step a =>
      have hnot_m : ~InImageN (m a) := by
        intro hex
        cases hex with
        | intro a' ha' => exact h_disjoint a a' ha'
      have hyes_n : InImageN (n a) := Exists.intro a rfl
      dsimp [f]
      rw [dif_neg hnot_m, dif_pos hyes_n]
      have ha_eq : Classical.choose hyes_n = a :=
        hn_inj _ _ (Classical.choose_spec hyes_n).symm
      rw [ha_eq]
  let s : Quot (CoeqRel m n) -> beta := Quot.lift f hf_resp
  apply Exists.intro s
  intro q
  refine Quot.ind (fun y => ?_) q
  dsimp [s, f]
  rcases hLEM (InImageN y) with h | h
  . rw [dif_pos h]
    have hy : y = n (Classical.choose h) := Classical.choose_spec h
    rw [hy]
    exact Quot.sound (CoeqRel.step (Classical.choose h))
  . rw [dif_neg h]

theorem diaconescu_corollary : SubobjectsHaveComplements := by
  apply complements_of_epimorphisms_split
  intro alpha beta f hf_surj
  exact Exists.intro
    (fun y => Classical.choose (hf_surj y))
    (fun y => Classical.choose_spec (hf_surj y))

#print axioms complements_of_epimorphisms_split
#print axioms coequalizer_splits_of_complements
#print axioms diaconescu_corollary

end DiaconescuTheorem
