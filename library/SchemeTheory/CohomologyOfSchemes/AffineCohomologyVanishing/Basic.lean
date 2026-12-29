/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing

/-!
# Cohomology of quasi-coherent modules on affine opens, and affine higher direct images

Let `X` be a scheme and `F` a quasi-coherent `𝒪_X`-module. [Stacks, Tag 01XB] asserts that
`Hᵖ(U, F) = 0` for every affine open `U ⊆ X` and every `p > 0`, and [Stacks, Tag 01XC] deduces
that `Rⁱ f_* F = 0` for `i > 0` whenever `f : X ⟶ S` is an affine morphism.

Tag 01XB is Čech theory. The affine opens of `X` form a basis, every open covering of an
affine open is refined by a covering by basic opens of a finite family of sections generating
the unit ideal, all the intersections occurring in the Čech complex of such a covering are
again affine opens, and the Čech cohomology of such a covering vanishes in positive degrees by
[Stacks, Tag 01X9]. So [Stacks, Tag 01EW] applies.

Tag 01XC is then local on the base. By [Stacks, Tag 01E4] the higher direct image `Rⁱ f_* F`
is the sheafification of the presheaf `V ↦ Hⁱ(f⁻¹(V), F)`. The preimage of an affine open is
affine because `f` is affine, so that presheaf vanishes on the affine opens; the affine opens
being a basis, all its stalks vanish, hence so does its sheafification.

## Main results

* `DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen` is [Stacks, Tag 01XB].
* `isZero_rightDerived_pushforward_of_isAffineHom` is [Stacks, Tag 01XC], and
  `isZero_rightDerivedPlus_pushforward_of_isAffineHom` is the same statement with the degree
  taken to be a natural number.

## Implementation notes

The index type of a `DCAG.Cohomology.Basis.OpenCover` is pinned to the universe of the
space, while [Stacks, Tag 01X9] is stated for a covering indexed by `Fin n`. The two Čech
complexes are compared by
`DCAG.CategoryTheory.CechComplex.isZero_homology_of_ulift`; nothing else is needed, because
the intersection selected by a tuple of lifted indices is the intersection selected by the
underlying tuple.

The vanishing of the sheafification is checked on stalks rather than by exhibiting a section:
`AddCommGrpCat.isZero_iff_subsingleton` turns vanishing of a group object into a
`Subsingleton`, and `TopCat.Presheaf.exists_mem_germ_eq_of_isBasis` writes any germ as the germ
of a section over a basis open.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction
open scoped ZeroObject

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

namespace DCAG.Cohomology.Affine

open DCAG.Cohomology.Basis DCAG.Cohomology.BasisCycles DCAG.Cohomology.Cech
open DCAG.CategoryTheory.CechComplex DCAG.Cohomology.HigherDirectImagePresheaf
open DCAG.RingTheory.CechAcyclicity

/-! ### Serre vanishing on an affine open -/

section Serre

variable {X : Scheme.{u}}

-- Stacks 01XB is `DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`
-- (Cohomology/Cech/AffineVanishing.lean:304).  This is an alias spelling of that
-- declaration, not a second copy of it.
export DCAG.Cohomology.Cech (isZero_hgroup_of_isAffineOpen)

end Serre

/-! ### Higher direct images along an affine morphism -/

section HigherDirectImage

/-- A presheaf of abelian groups vanishing on a basis has vanishing stalks. -/
public theorem isZero_stalk_of_isZero_on_basis {T : TopCat.{u}} {B : Set (Opens T)}
    (hB : Opens.IsBasis B) (P : TopCat.Presheaf AddCommGrpCat.{u} T)
    (hP : ∀ U ∈ B, IsZero (P.obj (op U))) (x : T) : IsZero (P.stalk x) := by
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩
  have hz (c : P.stalk x) : c = 0 := by
    obtain ⟨V, _hxV, hV, s, hs⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB P x c
    rw [← hs, (AddCommGrpCat.isZero_iff_subsingleton.mp (hP V hV)).elim s 0]
    simp
  rw [hz a, hz b]

/-- A presheaf of abelian groups on a scheme vanishing on all affine opens has vanishing
sheafification. -/
private theorem isZero_sheafification_of_isZero_on_affineOpens {S : Scheme.{u}}
    (P : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of S))
    (hP : ∀ U ∈ S.affineOpens, IsZero (P.obj (op U))) :
    IsZero ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of S))
      AddCommGrpCat.{u}).obj P) := by
  let J := Opens.grothendieckTopology (TopCat.of S)
  let F := (presheafToSheaf J AddCommGrpCat.{u}).obj P
  let Ftop : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of S) := ⟨F.1, F.2⟩
  have hTop : IsZero Ftop := by
    rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
    intro x
    have hUnit : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
    exact (isZero_stalk_of_isZero_on_basis S.isBasis_affineOpens P hP x).of_iso
      (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app P))).symm
  have hFtop : ∀ V : (Opens (TopCat.of S))ᵒᵖ, IsZero (Ftop.presheaf.obj V) :=
    (Functor.isZero_iff _).mp
      (Functor.map_isZero (TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of S)) hTop)
  exact IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf J AddCommGrpCat) F
    ((Functor.isZero_iff F.1).2 hFtop)

/-- **[Stacks, Tag 01XC] in a natural degree.** If `f : X ⟶ S` is an affine morphism of schemes
and `F` is a quasi-coherent `𝒪_X`-module, then `Rⁿ f_* F` vanishes for every `n > 0`. -/
theorem isZero_rightDerivedPlus_pushforward_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [IsAffineHom f] [F.IsQuasicoherent] (n : ℕ) (hn : 0 < n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus n).obj F) := by
  let RX := X.toLocallyRingedSpace.toRingedSpace
  let RS := S.toLocallyRingedSpace.toRingedSpace
  let g : RX ⟶ RS := f.toLRSHom.toShHom
  let _ : (modulePushforward g).IsRightAdjoint :=
    RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint g
  let _ : (modulePushforward g).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let _ : (cohFunctor (opensMap g) (structureSheafRing RX) (structureSheafRing RS)
      (structureSheafHom g)).Additive := by
    change (modulePushforward g ⋙ SheafOfModules.forget (structureSheafRing RS)).Additive
    infer_instance
  let Q := ((cohFunctor (opensMap g) (structureSheafRing RX) (structureSheafRing RS)
    (structureSheafHom g)).rightDerived n).obj F
  have hP : ∀ U ∈ S.affineOpens,
      IsZero (((PresheafOfModules.toPresheaf (structureSheafRing RS).obj).obj Q).obj (op U)) := by
    intro U hU
    exact (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F (f ⁻¹ᵁ U) (hU.preimage f) n
      hn).of_iso ((preimageCohomologyPresheaf_evaluation_iso g U n).app F)
  have hModuleSheaf :
      IsZero ((PresheafOfModules.sheafification (𝟙 (structureSheafRing RS).obj)).obj Q) := by
    let M := (PresheafOfModules.sheafification (𝟙 (structureSheafRing RS).obj)).obj Q
    let T := SheafOfModules.toSheaf (structureSheafRing RS)
    have hTM : IsZero (T.obj M) :=
      (isZero_sheafification_of_isZero_on_affineOpens _ hP).of_iso
        ((PresheafOfModules.sheafificationCompToSheaf (𝟙 (structureSheafRing RS).obj)).app Q)
    let z : M ⟶ 0 := (isZero_zero _).from_ M
    have hz : IsIso z :=
      (isIso_iff_of_reflects_iso z T).mp
        (isIso_of_source_target_iso_zero (T.map z) hTM.isoZero
          (T.map_isZero (isZero_zero _)).isoZero)
    exact (isZero_zero _).of_iso (asIso z)
  change IsZero (((modulePushforward g).rightDerivedPlus n).obj F)
  exact hModuleSheaf.of_iso ((higherDirectImage_iso_sheafify_preimageCohomology g n).app F)

/-- **[Stacks, Tag 01XC].** If `f : X ⟶ S` is an affine morphism of schemes and `F` is a
quasi-coherent `𝒪_X`-module, then `Rⁱ f_* F` vanishes for every `i > 0`. -/
@[stacks 01XC]
theorem isZero_rightDerived_pushforward_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [IsAffineHom f] [F.IsQuasicoherent] (i : ℤ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, Int.toNat_of_nonneg hi.le⟩
  exact isZero_rightDerivedPlus_pushforward_of_isAffineHom f F n (by exact_mod_cast hi)

end HigherDirectImage

end DCAG.Cohomology.Affine

end
