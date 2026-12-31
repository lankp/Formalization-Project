/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

/-!
# Properties of morphisms given by ring maps, on open covers

## Main results

* `AlgebraicGeometry.HasRingHomProperty.tfae_appLE`: a property of morphisms of schemes given by a
  property of ring maps can be tested on all affine opens, on open covers and on affine open covers.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A property local on the source and the target holds for `f` if it holds for the restrictions of
`f` to the members of an open cover of the target and of open covers of their preimages. -/
theorem IsZariskiLocalAtSource.of_isOpenCover_resLE {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P] [P.RespectsRight @IsOpenImmersion]
    {X S : Scheme.{u}} {f : X ⟶ S} {J : Type u} {V : J → S.Opens} (hV : IsOpenCover V)
    (hU : ∀ j, ∃ (I : Type u) (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
      ∀ i, P (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le))) :
    P f := by
  refine (IsZariskiLocalAtSource.iff_exists_resLE (P := P)).mpr fun x => ?_
  obtain ⟨j, hj⟩ := hV.exists_mem (f x)
  obtain ⟨I, U, hUeq, hP⟩ := hU j
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUeq.ge (show x ∈ f ⁻¹ᵁ V j from hj))
  exact ⟨V j, U i, hi, _, hP i⟩

/-- An open subset of a scheme is the union of the affine opens in it. -/
theorem Scheme.Opens.iSup_affineOpens_le_eq {X : Scheme.{u}} (W : X.Opens) :
    (⨆ U : {U : X.affineOpens // U.1 ≤ W}, U.1.1) = W := by
  refine le_antisymm (iSup_le fun i => i.2) fun x hx => ?_
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hxU⟩

/-- Let `P` be the property of morphisms of schemes given by a property `Q` of ring maps. For a
morphism `f : X ⟶ S` the following are equivalent:
1. `f` has `P`;
2. for all affine opens `U` of `X` and `V` of `S` with `U ⊆ f⁻¹(V)`, the ring map
`Γ(S, V) → Γ(X, U)` has `Q`;
3. there are an open cover of `S` and open covers of the preimages of its members such that the
restrictions of `f` have `P`;
4. there are such covers by affine opens whose ring maps have `Q`. -/
theorem HasRingHomProperty.tfae_appLE (P : MorphismProperty Scheme.{u})
    (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop) [HasRingHomProperty P Q]
    [P.RespectsRight @IsOpenImmersion] {X S : Scheme.{u}} (f : X ⟶ S) :
    List.TFAE [
      P f,
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V), Q (f.appLE V U hUV).hom,
      ∃ (J : Type u) (V : J → S.Opens), IsOpenCover V ∧
        ∀ j, ∃ (I : Type u) (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
          ∀ i, P (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → S.Opens), IsOpenCover V ∧ (∀ j, IsAffineOpen (V j)) ∧
        ∀ j, ∃ (I : Type u) (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
          (∀ i, IsAffineOpen (U i)) ∧
            ∀ i, Q (f.appLE (V j) (U i) ((le_iSup U i).trans hU.le)).hom] := by
  tfae_have 1 → 2 := fun hf U hU V hV hUV =>
    (HasRingHomProperty.iff_appLE (P := P)).mp hf ⟨V, hV⟩ ⟨U, hU⟩ hUV
  tfae_have 2 → 4 := fun h =>
    ⟨S.affineOpens, fun V => V.1, iSup_affineOpens_eq_top S, fun V => V.2, fun V =>
      ⟨_, fun U : {U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ V.1} => U.1.1,
        Scheme.Opens.iSup_affineOpens_le_eq _, fun U => U.1.2, fun U => h _ U.1.2 _ V.2 U.2⟩⟩
  tfae_have 4 → 3 := by
    rintro ⟨J, V, hV, hVa, h⟩
    refine ⟨J, V, hV, fun j => ?_⟩
    obtain ⟨I, U, hU, hUa, hQ⟩ := h j
    refine ⟨I, U, hU, fun i => ?_⟩
    have : IsAffine (U i) := hUa i
    have : IsAffine (V j) := hVa j
    rw [HasRingHomProperty.iff_of_isAffine (P := P)]
    exact ((HasRingHomProperty.isLocal_ringHomProperty P).respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f (V j) (U i) _)).mpr (hQ i)
  tfae_have 3 → 1 := fun ⟨_, _, hV, hU⟩ =>
    IsZariskiLocalAtSource.of_isOpenCover_resLE hV hU
  tfae_finish

end AlgebraicGeometry
