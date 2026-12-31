/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/LocalNullHomotopy.lean and
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/
LocalNullHomotopyOverSlices.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
import Preliminaries.ModulesOnSites.OverFunctorFree
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Local null homotopy of morphisms from a strictly perfect complex

Let `α : E ⟶ F` be a morphism of complexes of modules on a ringed space, with `E` strictly perfect.
If the cohomology of `F` vanishes in every degree in which `E` can be nonzero, then `α` is null
homotopic on an open neighbourhood of every point. The homotopy is built by descending induction on
the degree.

## Main results

* `DCAG.Cohomology.LocalNullHomotopy.exists_local_factor_d`: a cocycle with source a direct summand
  of a finite free module is locally a coboundary, in a degree in which the complex is exact.
* `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_isZero_homology`: the local null
  homotopy.

## References

* [Stacks Project, Tag 08C7](https://stacks.math.columbia.edu/tag/08C7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe v₁ v₂ v₃ u₁ u₂ u₃ u

section Homotopy

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] {D' : Type u₃} [Category.{v₃} D'] [Preadditive D']

/-- Let `φ` be a morphism of complexes and let `ψ` be a null homotopic one which agrees with `φ`
above the degree `m`. If `φᵐ - ψᵐ = h ≫ d` for some `h : Aᵐ ⟶ Bᵐ⁻¹`, then `φ` agrees above the
degree `m - 1` with a null homotopic morphism. -/
private theorem exists_nullHomotopic_of_comp_d_eq {A B : CochainComplex D ℤ} (φ ψ : A ⟶ B)
    (H : Homotopy ψ 0) (m : ℤ) (hag : ∀ i : ℤ, m < i → φ.f i = ψ.f i)
    (h : A.X m ⟶ B.X (m - 1)) (hh : h ≫ B.d (m - 1) m = φ.f m - ψ.f m) :
    ∃ ψ' : A ⟶ B, Nonempty (Homotopy ψ' 0) ∧ ∀ i : ℤ, m - 1 < i → φ.f i = ψ'.f i := by
  let s (i j : ℤ) : A.X i ⟶ B.X j :=
    if hi : i = m then if hj : j = m - 1 then
      (A.XIsoOfEq hi).hom ≫ h ≫ (B.XIsoOfEq hj).inv else 0 else 0
  have hzero (i j : ℤ) (hij : ¬ (ComplexShape.up ℤ).Rel j i) : s i j = 0 := by
    by_cases hi : i = m
    · have hj : j ≠ m - 1 := fun hj ↦ hij (by simp only [ComplexShape.up_Rel]; lia)
      simp [s, hi, hj]
    · simp [s, hi]
  have hδ (i : ℤ) : (Homotopy.nullHomotopicMap s).f i =
      A.d i (i + 1) ≫ s (i + 1) i + s i (i - 1) ≫ B.d (i - 1) i := by
    change dNext i s + prevD i s = _
    rw [dNext_eq s (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq s (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
  refine ⟨ψ + Homotopy.nullHomotopicMap s,
    ⟨(H.add (Homotopy.nullHomotopy s hzero)).trans (Homotopy.ofEq (add_zero 0))⟩, fun i hi ↦ ?_⟩
  rw [HomologicalComplex.add_f_apply, hδ i, show s (i + 1) i = 0 by simp [s, show i + 1 ≠ m by lia],
    comp_zero, zero_add]
  rcases eq_or_lt_of_le (show m ≤ i by lia) with rfl | hlt
  · simp [s, hh]
  · simp [s, hlt.ne', hag i hlt]

/-- The preceding statement for a morphism which is only given after an additive functor `F`, with
the morphism `h` only given after a further additive functor `G`: the null homotopic morphism then
exists after a functor `H` isomorphic to `G ∘ F`. -/
private theorem exists_nullHomotopic_of_compIso {F : C ⥤ D} {G : D ⥤ D'} {H : C ⥤ D'} [F.Additive]
    [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) {A B : CochainComplex C ℤ} (α : A ⟶ B)
    (ψ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) (h₀ : Homotopy ψ 0) (m : ℤ)
    (hag : ∀ i : ℤ, m < i → F.map (α.f i) = ψ.f i)
    (h : G.obj (F.obj (A.X m)) ⟶ G.obj (F.obj (B.X (m - 1))))
    (hh : h ≫ G.map (F.map (B.d (m - 1) m)) =
      G.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α).f m - ψ.f m)) :
    ∃ ψ' : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶
        (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj B,
      Nonempty (Homotopy ψ' 0) ∧ ∀ i : ℤ, m - 1 < i → H.map (α.f i) = ψ'.f i := by
  obtain ⟨ψ₁, ⟨H₁⟩, hag₁⟩ := exists_nullHomotopic_of_comp_d_eq
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α))
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ)
    ((G.mapHomotopy h₀).trans (Homotopy.ofEq (Functor.map_zero _ _ _))) m
    (fun i hi ↦ congrArg G.map (hag i hi)) h (hh.trans G.map_sub)
  let eC := Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)
  refine ⟨eC.inv.app A ≫ ψ₁ ≫ eC.hom.app B,
    ⟨((H₁.compRight (eC.hom.app B)).compLeft (eC.inv.app A)).trans (Homotopy.ofEq (by simp))⟩,
    fun i hi ↦ ?_⟩
  have hi' : G.map (F.map (α.f i)) = ψ₁.f i := hag₁ i hi
  change _ = e.inv.app (A.X i) ≫ ψ₁.f i ≫ e.hom.app (B.X i)
  rw [← hi']
  simpa using (NatIso.naturality_1 e (α.f i)).symm

end Homotopy

namespace DCAG.Cohomology.LocalNullHomotopy

open _root_.SheafOfModules _root_.StrictlyPerfect

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [HasPullbacks C] {R : Sheaf J RingCat.{u}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasPullbacks C] in
/-- Restriction of a complex of modules to a slice preserves exactness in a degree. -/
theorem exactAt_map_overFunctor [HasBinaryProducts C] [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (U : C)
    {G : CochainComplex (SheafOfModules.{u} R) ℤ} (m : ℤ) (hG : G.ExactAt m) :
    (((overFunctor.{u} R U).mapHomologicalComplex (ComplexShape.up ℤ)).obj G).ExactAt m :=
  hG.map (overFunctor.{u} R U)

/-- Let `A` be a direct summand of a free `R|_Y`-module of finite rank and let `G` be a complex of
`R|_Y`-modules which is exact in degree `m`. Then a morphism `β : A ⟶ Gᵐ` with `β ≫ d = 0` is of the
form `h ≫ d` after restriction along the arrows of a covering sieve of `Y`. -/
@[sga "6 I 1.3" "more general"]
theorem exists_local_factor_d {Y : C} {A : SheafOfModules.{u} (R.over Y)}
    {G : CochainComplex (SheafOfModules.{u} (R.over Y)) ℤ}
    {I : Type u} [Finite I] (ρ : Retract A (free I))
    (m : ℤ) (hG : G.ExactAt m) (β : A ⟶ G.X m) (hβ : β ≫ G.d m (m + 1) = 0) :
    ∃ S : Sieve Y, S ∈ J Y ∧ ∀ ⦃V : C⦄ (g : V ⟶ Y), S g →
      ∃ h : (overMap.{u} R g).obj A ⟶ (overMap.{u} R g).obj (G.X (m - 1)),
        h ≫ (overMap.{u} R g).map (G.d (m - 1) m) = (overMap.{u} R g).map β := by
  rw [G.exactAt_iff' (m - 1) m (m + 1) (by simp) (by simp)] at hG
  let S := G.sc' (m - 1) m (m + 1)
  have hepi : Epi S.toCycles := hG.epi_toCycles
  obtain ⟨T, hT, hlift⟩ := DCAG.StrictlyPerfect.LocalLiftingOverSlice.exists_local_lift
    (S.liftCycles β hβ) S.toCycles ρ
  refine ⟨T, hT, fun V g hg ↦ ?_⟩
  obtain ⟨l, hl⟩ := hlift g hg
  refine ⟨l, ?_⟩
  calc l ≫ (overMap.{u} R g).map (G.d (m - 1) m)
      = l ≫ (overMap.{u} R g).map (S.toCycles ≫ S.iCycles) :=
        (congrArg (l ≫ (overMap.{u} R g).map ·) S.toCycles_i).symm
    _ = (overMap.{u} R g).map (S.liftCycles β hβ ≫ S.iCycles) := by
      rw [Functor.map_comp, reassoc_of% hl, ← Functor.map_comp]
    _ = (overMap.{u} R g).map β := by rw [S.liftCycles_i]

end DCAG.Cohomology.LocalNullHomotopy

namespace AlgebraicGeometry.RingedSpace

open _root_.SheafOfModules StrictlyPerfect DCAG.Cohomology.LocalNullHomotopy

variable {X : RingedSpace.{u, u}}

/-- The restriction of a direct summand of a finite free module to the slice over `U` is a direct
summand of a free module of finite rank. -/
theorem exists_retract_free_of_isDirectSummandOfFiniteFree {E : OXMod.{u, u} X}
    (hE : IsDirectSummandOfFiniteFree E) (U : Opens X.carrier) :
    ∃ n : ℕ, Nonempty (Retract ((overFunctor.{u} (structureSheafOfRings X) U).obj E)
      (free (R := (structureSheafOfRings X).over U) (ULift.{u} (Fin n)))) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract E).mp hE
  exact ⟨n, ⟨(ρ.map (overFunctor.{u} (structureSheafOfRings X) U)).trans
    (((overFunctor.{u} (structureSheafOfRings X) U).mapIso (finiteFreeIsoFree X n)).trans
      (overFunctorFreeIso (structureSheafOfRings X) U (ULift.{u} (Fin n))).symm).retract⟩⟩

variable {E F : CochainComplex (OXMod.{u, u} X) ℤ} (α : E ⟶ F)

/-- On the slice over `U` there is a null homotopic morphism which agrees with `α` in every degree
above `n`. -/
private def HasNullHomotopyAbove (U : Opens X.carrier) (n : ℤ) : Prop :=
  ∃ ψ : ((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E ⟶
      ((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj F,
    Nonempty (Homotopy ψ 0) ∧
      ∀ i : ℤ, n < i → (overFunctor.{u} (structureSheafOfRings X) U).map (α.f i) = ψ.f i

/-- Two morphisms from the restriction of a zero module to a slice are equal. -/
private theorem overFunctor_hom_ext_of_isZero {Z : OXMod.{u, u} X} (hZ : IsZero Z)
    (U : Opens X.carrier) {W : SheafOfModules.{u} ((structureSheafOfRings X).over U)}
    (f g : (overFunctor.{u} (structureSheafOfRings X) U).obj Z ⟶ W) : f = g :=
  ((overFunctor.{u} (structureSheafOfRings X) U).map_isZero hZ).eq_of_src _ _

/-- The induction step in a degree in which `Eᵐ` is a direct summand of a finite free module and `F`
is exact. -/
private theorem HasNullHomotopyAbove.exists_sub_one {α : E ⟶ F} {m : ℤ} {U : Opens X.carrier}
    (hU : HasNullHomotopyAbove α U m) (hE : IsDirectSummandOfFiniteFree (E.X m))
    (hF : IsZero (F.homology m)) {x : X.carrier} (hxU : x ∈ U) :
    ∃ V : Opens X.carrier, x ∈ V ∧ HasNullHomotopyAbove α V (m - 1) := by
  obtain ⟨ψ, ⟨H⟩, hag⟩ := hU
  obtain ⟨n, ⟨ρ⟩⟩ := exists_retract_free_of_isDirectSummandOfFiniteFree hE U
  let T := (overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex (ComplexShape.up ℤ)
  have hex : (T.obj F).ExactAt m :=
    exactAt_map_overFunctor U m ((F.exactAt_iff_isZero_homology m).mpr hF)
  have hβ : ((T.map α).f m - ψ.f m) ≫ (T.obj F).d m (m + 1) = 0 := by
    have hm : (T.map α).f (m + 1) = ψ.f (m + 1) := hag (m + 1) (by lia)
    rw [Preadditive.sub_comp, (T.map α).comm, ψ.comm, hm, sub_self]
  obtain ⟨S, hS, hlift⟩ := exists_local_factor_d ρ m hex _ hβ
  obtain ⟨V, g, hSg, hxV⟩ := hS x hxU
  obtain ⟨h, hh⟩ := hlift g hSg
  exact ⟨V, hxV, exists_nullHomotopic_of_compIso
    (overFunctorMap.{u} (structureSheafOfRings X) g) α ψ H m hag h hh⟩

/-- The induction: above every degree `b - k`, some neighbourhood of `x` carries a null homotopic
morphism which agrees with `α`. -/
private theorem exists_hasNullHomotopyAbove (a b : ℤ)
    (hE : ∀ i : ℤ, IsDirectSummandOfFiniteFree (E.X i))
    (hE₀ : ∀ i : ℤ, i < a → IsZero (E.X i)) (hb : ∀ i : ℤ, b < i → IsZero (E.X i))
    (hF : ∀ i : ℤ, a ≤ i → IsZero (F.homology i)) (x : X.carrier) (k : ℕ) :
    ∃ U : Opens X.carrier, x ∈ U ∧ HasNullHomotopyAbove α U (b - k) := by
  induction k with
  | zero => exact ⟨⊤, trivial, 0, ⟨Homotopy.refl 0⟩,
      fun i hi ↦ overFunctor_hom_ext_of_isZero (hb i (by simpa using hi)) ⊤ _ _⟩
  | succ k ih =>
    obtain ⟨U, hxU, hU⟩ := ih
    rw [show b - ((k + 1 : ℕ) : ℤ) = b - (k : ℤ) - 1 by push_cast; ring]
    by_cases hm : b - (k : ℤ) < a
    · obtain ⟨ψ, H, hag⟩ := hU
      refine ⟨U, hxU, ψ, H, fun i hi ↦ ?_⟩
      rcases eq_or_lt_of_le (show b - (k : ℤ) ≤ i by lia) with rfl | hlt
      · exact overFunctor_hom_ext_of_isZero (hE₀ _ hm) U _ _
      · exact hag i hlt
    · exact hU.exists_sub_one (hE _) (hF _ (not_lt.mp hm)) hxU

/-- Let `α : E ⟶ F` be a morphism of complexes of `O_X`-modules with `E` strictly perfect and
`Eⁱ = 0` for `i < a`. If `Hⁱ(F) = 0` for `i ≥ a`, then every point of `X` has an open neighbourhood
on which `α` is null homotopic. -/
@[stacks 08C7 "part (2)", sga "6 I 4.1" "ringed space"]
theorem exists_local_homotopy_zero_of_isZero_homology (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE₀ : ∀ i : ℤ, i < a → IsZero (E.X i))
    (hF : ∀ i : ℤ, a ≤ i → IsZero (F.homology i)) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      Nonempty (Homotopy
        (((overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) 0) := by
  obtain ⟨b, hb⟩ := hE.exists_forall_gt_isZero
  obtain ⟨U, hxU, ψ, ⟨H⟩, hag⟩ := exists_hasNullHomotopyAbove α a b hE.directSummand hE₀ hb hF x
    ((b - a).toNat + 1)
  refine ⟨U, hxU, ⟨(Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun i ↦ ?_)).trans H⟩⟩
  by_cases hi : b - (((b - a).toNat + 1 : ℕ) : ℤ) < i
  · exact hag i hi
  · exact overFunctor_hom_ext_of_isZero (hE₀ i (by lia)) U _ _

end AlgebraicGeometry.RingedSpace

end
