/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.KProjectiveCoproducts
import FourierMukai.ForMathlib.Algebra.Homology.HomotopyCategory.Telescope
import FourierMukai.ForStacks.Algebra.Homology.StupidTruncation
import FourierMukai.WeakApproximability.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Complexes in a coproduct and extension closure

Let `C` be an abelian category and `S` a class of objects of its derived category `D(C)`, with
`Coprod S` its closure under isomorphisms, coproducts and extensions
(`FourierMukai.WeakApproximability.Coprod`).  A complex lies in `Coprod S` in the following cases:

* it is a brutal truncation `σ^{≥a} K` of a complex `K` bounded above whose terms, placed in their
  degrees, lie in `Coprod S`: by induction on the number of degrees, removing the bottom term
  (`coprod_Q_stupidTrunc`);
* it is a coproduct of K-projective complexes of `Coprod S`, which is a coproduct in `D(C)`
  (`coprod_Q_coproductComplex`);
* it is a complex of projectives in degrees `≤ 0`, its terms, placed in their degrees, lie in
  `Coprod S`, and `Coprod S` is stable under the shift by one: the complex is the colimit of its
  brutal truncations `σ^{≥-n}`, whose successive maps are degreewise split, so the telescope
  presents it as a cone of coproducts (`coprod_Q_obj_projective_of_isStrictlyLE_zero`).

The brutal truncations are AxiomMath's (`StacksDraft.StupidTruncation`, StacksFrontier,
`Algebra/Homology/StupidTruncation.lean`).

## Main results

* `FourierMukai.WeakApproximability.coprod_Q_stupidTrunc`: brutal truncations of a complex bounded
  above.
* `FourierMukai.WeakApproximability.coprod_Q_coproductComplex`: coproducts of K-projective
  complexes.
* `FourierMukai.WeakApproximability.coprod_Q_pt_of_telescope`: colimits of sequences of K-projective
  complexes with degreewise split maps.
* `FourierMukai.WeakApproximability.coprod_Q_obj_projective_of_isStrictlyLE_zero`: complexes of
  projectives in degrees `≤ 0`.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ComplexShape (embeddingUpIntGE)
open HomologicalComplex StacksDraft.StupidTruncation

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section Derived

variable [HasDerivedCategory.{w} C]

/-- The degreewise coproduct of K-projective complexes that lie in `Coprod S` lies in `Coprod S`: it
is a coproduct in the derived category. -/
theorem coprod_Q_coproductComplex {ι : Type w'} [Small.{w} ι] [HasCoproductsOfShape ι C]
    (S : ObjectProperty (DerivedCategory C)) (K : ι → CochainComplex C ℤ)
    [∀ i, (K i).IsKProjective]
    (hK : ∀ i, Coprod.{w} S (DerivedCategory.Q.obj (K i))) :
    Coprod.{w} S (DerivedCategory.Q.obj (CochainComplex.coproductCocone K).pt) := by
  let pres : ColimitPresentation (Discrete ι)
      (DerivedCategory.Q.obj (CochainComplex.coproductCocone K).pt) :=
    { diag := Discrete.functor (fun i ↦ DerivedCategory.Q.obj (K i))
      ι := (DerivedCategory.coproductCofan K).ι
      isColimit := DerivedCategory.isColimitCoproductCofan K }
  exact Coprod.of_colimitPresentation (P := S)
    (pres.reindex (Discrete.equivalence (equivShrink.{w} ι)).inverse)
    (fun j ↦ hK ((equivShrink.{w} ι).symm j.as))

/-- The colimit of a sequence of K-projective complexes whose successive maps are degreewise split
lies in `Coprod S` when the terms of the sequence do and `Coprod S` is stable under the shift by
one. -/
theorem coprod_Q_pt_of_telescope (S : ObjectProperty (DerivedCategory C))
    [HasCoproductsOfShape ℕ C] [HasColimitsOfShape ℕ C]
    (P : ℕ ⥤ CochainComplex C ℤ) (c : Cocone P) (hc : IsColimit c)
    [∀ n, (P.obj n).IsKProjective]
    (q : ∀ n i, (P.obj (n + 1)).X i ⟶ (P.obj n).X i)
    (hq : ∀ n i, (Telescope.step P n).f i ≫ q n i = 𝟙 _)
    (hP : ∀ n, Coprod.{w} S (DerivedCategory.Q.obj (P.obj n)))
    (hshift : ∀ {X : DerivedCategory C}, Coprod.{w} S X → Coprod.{w} S (X⟦(1 : ℤ)⟧)) :
    Coprod.{w} S (DerivedCategory.Q.obj c.pt) := by
  let σ := fun i ↦ CochainComplex.Telescope.splitting P c hc q hq i
  have hS : (CochainComplex.Telescope.shortComplex P c).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i ↦ (σ i).shortExact)
  let T := DerivedCategory.triangleOfSES hS
  have hT : T ∈ distTriang (DerivedCategory C) := DerivedCategory.triangleOfSES_distinguished hS
  have hcop : Coprod.{w} S (DerivedCategory.Q.obj (CochainComplex.Telescope.coproduct P)) :=
    (Coprod.{w} S).prop_of_iso (DerivedCategory.Q.mapIso (CochainComplex.Telescope.coproductIso P))
      (coprod_Q_coproductComplex S (fun n ↦ P.obj n) hP)
  exact Coprod.of_extension T.rotate ((rotate_distinguished_triangle T).1 hT)
    hcop (hshift hcop)

/-- The brutal truncation `σ^{≥a} K` of a complex `K` in degrees `< a + n` lies in `Coprod S` when
the terms of `K` in the degrees `a, …, a + n - 1`, placed in their degrees, do. -/
theorem coprod_Q_stupidTrunc (S : ObjectProperty (DerivedCategory C)) (K : CochainComplex C ℤ)
    (n : ℕ) (a : ℤ) (hK : ∀ i, a + n ≤ i → IsZero (K.X i))
    (hterm : ∀ i, a ≤ i → i < a + n →
      Coprod.{w} S (DerivedCategory.Q.obj ((single C (.up ℤ) i).obj (K.X i)))) :
    Coprod.{w} S (DerivedCategory.Q.obj (K.stupidTrunc (embeddingUpIntGE a))) := by
  induction n generalizing a with
  | zero =>
    refine Coprod.of_isZero (Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 ?_))
    ext i
    refine IsZero.eq_of_src ?_ _ _
    by_cases hi : a ≤ i
    · exact (hK i (by simpa using hi)).of_iso (stupidTruncGEXIso K a i hi)
    · exact CochainComplex.isZero_of_isStrictlyGE _ a i (by lia)
  | succ n ih =>
    have hS := stupidTruncGEShortComplex_shortExact K a
    exact .of_extension _ (DerivedCategory.triangleOfSES_distinguished hS)
      (ih (a + 1) (fun i hi ↦ hK i (by push_cast; lia))
        fun i h₁ h₂ ↦ hterm i (by lia) (by push_cast; lia))
      (hterm a le_rfl (by lia))

end Derived

/-- A complex of projectives in degrees `≤ 0` lies in `Coprod S` when its terms, placed in their
degrees, do and `Coprod S` is stable under the shift by one. -/
theorem coprod_Q_obj_projective_of_isStrictlyLE_zero [HasDerivedCategory.{w} C]
    [HasCoproductsOfShape ℕ C] [HasColimitsOfShape ℕ C] (K : CochainComplex C ℤ)
    (S : ObjectProperty (DerivedCategory C)) [K.IsStrictlyLE 0] [∀ i, Projective (K.X i)]
    (hterm : ∀ i : ℤ, i ≤ 0 →
      Coprod.{w} S (DerivedCategory.Q.obj ((single C (.up ℤ) i).obj (K.X i))))
    (hshift : ∀ {X : DerivedCategory C}, Coprod.{w} S X → Coprod.{w} S (X⟦(1 : ℤ)⟧)) :
    Coprod.{w} S (DerivedCategory.Q.obj K) := by
  have hX (a i : ℤ) : a ≤ i ∨ IsZero ((K.stupidTrunc (embeddingUpIntGE a)).X i) :=
    or_iff_not_imp_left.2 fun h ↦ CochainComplex.isZero_of_isStrictlyGE _ a i (by lia)
  have hproj (n : ℕ) :
      CochainComplex.IsKProjective (K.stupidTrunc (embeddingUpIntGE (-(n : ℤ)))) := by
    have (i : ℤ) : Projective ((K.stupidTrunc (embeddingUpIntGE (-(n : ℤ)))).X i) :=
      (hX _ i).elim (fun h ↦ .of_iso (stupidTruncGEXIso K _ i h).symm inferInstance)
        fun h ↦ h.projective
    have : CochainComplex.IsStrictlyLE (K.stupidTrunc (embeddingUpIntGE (-(n : ℤ)))) 0 :=
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦ (hX _ i).elim
        (fun h ↦ (K.isZero_of_isStrictlyLE 0 i hi).of_iso (stupidTruncGEXIso K _ i h)) id
    exact CochainComplex.isKProjective_of_projective _ 0
  have hsplit (n : ℕ) (i : ℤ) : ∃ q, (stupidTruncGEMapLE K
      (show -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ) by lia)).f i ≫ q = 𝟙 _ := by
    obtain h | h := hX (-(n : ℤ)) i
    · rw [stupidTruncGEMapLE_f K _ i h]
      exact ⟨inv _, IsIso.hom_inv_id _⟩
    · exact ⟨0, h.eq_of_src _ _⟩
  choose q hq using hsplit
  have : ∀ n, (((Nat.mono_cast (α := ℤ)).functor ⋙ stupidTruncTower K).obj n).IsKProjective := hproj
  refine coprod_Q_pt_of_telescope S _ (CochainComplex.stupidTruncCocone K)
    (CochainComplex.isColimitStupidTruncCocone K)
    q hq (fun n ↦ ?_) hshift
  exact coprod_Q_stupidTrunc S K (n + 1) (-(n : ℤ))
    (fun i hi ↦ K.isZero_of_isStrictlyLE 0 i (by push_cast at hi; lia))
    fun i _ hi ↦ hterm i (by push_cast at hi; lia)

end FourierMukai.WeakApproximability
