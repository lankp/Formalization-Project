/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationTriangles

/-!
# Dévissage of a bounded object of a derived category by its cohomology

Let `C` be an abelian category, `B` a property of objects of `C` containing the zero objects and
closed under isomorphisms, `F : D(C) ⥤ T` a triangulated functor and `P` a triangulated
subcategory of `T` closed under isomorphisms.  If `F` sends `M[-n]` into `P` for every `M` in `B`
and every `n`, then it sends into `P` every object of `D(C)` with bounded cohomology lying in
`B`.  Equivalently, a bounded object is built, by finitely many extensions, out of its shifted
cohomology objects.

## Main results

* `DerivedCategory.prop_map_Q_obj_of_isGE_of_isLE`: the statement for a complex `K` with
  cohomology in `B`, concentrated in degrees `[a, a + n]`.
* `DerivedCategory.prop_map_obj_of_isGE_of_isLE`: the same for an object of `D(C)` in degrees
  `[a, b]`.

## Implementation notes

The proof is an induction on the length of the amplitude.  It splits off the lowest cohomology
with AxiomMath's distinguished triangle `H^a(K)[-a] ⟶ τ_{≥a} K ⟶ τ_{≥a+1} K ⟶` of Stacks 08J5
(`DerivedCategory.triangleTruncGETruncGESucc_distinguished`).

## References

* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- The cohomology of `τ_{≥ a} K` in a degree `i ≥ a` is that of `K`. -/
noncomputable def homologyTruncGEIso (K : CochainComplex C ℤ) (a i : ℤ) (hi : a ≤ i) :
    K.homology i ≅ (K.truncGE a).homology i :=
  have := K.quasiIsoAt_πTruncGE a i hi
  asIso (HomologicalComplex.homologyMap (K.πTruncGE a) i)

/-- The cohomology objects of `τ_{≥ a} K` lie in `B` when those of `K` do. -/
theorem prop_homology_truncGE (B : ObjectProperty C) [B.ContainsZero]
    [B.IsClosedUnderIsomorphisms] {K : CochainComplex C ℤ} (hK : ∀ i, B (K.homology i)) (a i : ℤ) :
    B ((K.truncGE a).homology i) := by
  rcases lt_or_ge i a with h | h
  · exact B.prop_of_isZero ((K.truncGE a).exactAt_of_isGE a i h).isZero_homology
  · exact B.prop_of_iso (homologyTruncGEIso K a i h) (hK i)

/-- `τ_{≥ a} K` is concentrated in degrees `≤ b` when `K` is. -/
theorem isLE_truncGE {K : CochainComplex C ℤ} {b : ℤ} (hK : K.IsLE b) (a : ℤ) :
    (K.truncGE a).IsLE b := by
  refine ((K.truncGE a).isLE_iff b).2 fun i hi => ?_
  rcases lt_or_ge i a with h | h
  · exact (K.truncGE a).exactAt_of_isGE a i h
  · have := K.quasiIsoAt_πTruncGE a i h
    exact (exactAt_iff_of_quasiIsoAt (K.πTruncGE a) i).1
      (K.exactAt_of_isLE b i hi)

end CochainComplex

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {T : Type*} [Category T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (F : DerivedCategory C ⥤ T) [F.CommShift ℤ] [F.IsTriangulated]
  (P : ObjectProperty T) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (B : ObjectProperty C)

variable {F P B} in
/-- One step of the dévissage: if `F (τ_{≥ a+1} K)` lies in `P`, so does `F K`, for `K`
concentrated in degrees `≥ a` with `H^a(K)` in `B`.  The triangle
`H^a(K)[-a] ⟶ τ_{≥a} K ⟶ τ_{≥a+1} K ⟶` of Stacks 08J5 is distinguished, and `τ_{≥a} K ≅ K`. -/
theorem prop_map_Q_obj_of_truncGE
    (hB : ∀ M : C, B M → ∀ m : ℤ, P (F.obj ((singleFunctor C m).obj M)))
    {K : CochainComplex C ℤ} {a : ℤ} (hGE : K.IsGE a) (hK : B (K.homology a))
    (h : P (F.obj (Q.obj (K.truncGE (a + 1))))) : P (F.obj (Q.obj K)) := by
  have hT := F.map_distinguished _ (triangleTruncGETruncGESucc_distinguished K a)
  have h₁ : P (F.obj (Q.obj ((HomologicalComplex.single C (ComplexShape.up ℤ) a).obj
      (K.homology a)))) :=
    P.prop_of_iso (F.mapIso ((singleFunctorIsoCompQ C a).app (K.homology a))) (hB _ hK a)
  have h₂ := P.ext_of_isTriangulatedClosed₂ _ hT h₁ h
  have : QuasiIso (K.πTruncGE a) := (K.quasiIso_πTruncGE_iff a).2 hGE
  exact P.prop_of_iso (F.mapIso (asIso (Q.map (K.πTruncGE a)))).symm h₂

/-- **Dévissage of a bounded complex by its cohomology.**  Let `F : D(C) ⥤ T` be triangulated
and `P` a triangulated subcategory of `T`.  If `F (M[-m])` lies in `P` for every `M` in `B` and
every `m`, then `F K` lies in `P` for every complex `K` whose cohomology lies in `B` and is
concentrated in degrees `[a, a + n]`. -/
theorem prop_map_Q_obj_of_isGE_of_isLE [B.ContainsZero] [B.IsClosedUnderIsomorphisms]
    (hB : ∀ M : C, B M → ∀ m : ℤ, P (F.obj ((singleFunctor C m).obj M))) (n : ℕ) :
    ∀ (K : CochainComplex C ℤ) (a : ℤ), K.IsGE a → K.IsLE (a + n) →
      (∀ i, B (K.homology i)) → P (F.obj (Q.obj K)) := by
  induction n with
  | zero =>
    intro K a hGE hLE hK
    refine prop_map_Q_obj_of_truncGE hB hGE (hK a) (P.prop_of_isZero (F.map_isZero ?_))
    have : (K.truncGE (a + 1)).IsLE a := K.isLE_truncGE (by simpa using hLE) (a + 1)
    exact TStructure.t.isZero (Q.obj (K.truncGE (a + 1))) a (a + 1)
  | succ n ih =>
    intro K a hGE hLE hK
    refine prop_map_Q_obj_of_truncGE hB hGE (hK a) (ih _ (a + 1) inferInstance ?_
      (K.prop_homology_truncGE B hK (a + 1)))
    exact K.isLE_truncGE (by rwa [show a + 1 + (n : ℤ) = a + ((n + 1 : ℕ) : ℤ) by push_cast; ring])
      (a + 1)

/-- **Dévissage of a bounded object of `D(C)` by its cohomology.**  Let `F : D(C) ⥤ T` be
triangulated and `P` a triangulated subcategory of `T`.  If `F (M[-m])` lies in `P` for every
`M` in `B` and every `m`, then `F X` lies in `P` for every `X` in `D(C)` concentrated in degrees
`[a, b]` whose cohomology objects lie in `B`. -/
theorem prop_map_obj_of_isGE_of_isLE [hB₀ : B.ContainsZero] [hBi : B.IsClosedUnderIsomorphisms]
    (hB : ∀ M : C, B M → ∀ m : ℤ, P (F.obj ((singleFunctor C m).obj M)))
    (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b]
    (hX : ∀ i, B ((homologyFunctor C i).obj X)) : P (F.obj X) := by
  let e := Q.objObjPreimageIso X
  have hGE : (Q.objPreimage X).IsGE a := (isGE_Q_obj_iff _ a).1 (TStructure.t.isGE_of_iso e.symm a)
  have hLE : (Q.objPreimage X).IsLE (a + (b - a).toNat) := by
    have : (Q.objPreimage X).IsLE b := (isLE_Q_obj_iff _ b).1 (TStructure.t.isLE_of_iso e.symm b)
    exact (Q.objPreimage X).isLE_of_le b _ (by lia)
  refine P.prop_of_iso (F.mapIso e) (prop_map_Q_obj_of_isGE_of_isLE F P B hB _ _ a hGE hLE
    fun i => B.prop_of_iso ((homologyFunctorFactors C i).app _) ?_)
  exact B.prop_of_iso ((homologyFunctor C i).mapIso e.symm) (hX i)

end DerivedCategory
