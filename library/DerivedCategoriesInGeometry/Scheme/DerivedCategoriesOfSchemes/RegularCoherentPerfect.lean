/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RegularCoherentPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism
public import SchemeTheory.MoreOnMorphisms.Perfect.TildeModel
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
import Preliminaries.CohomologyOfSheaves.RestrictExact
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors

/-!
# Coherent modules on a regular scheme are perfect

## Main definitions

* `AlgebraicGeometry.restrictIsoTilde`: the restriction of a quasi-coherent module to an affine open
  `V` is the module associated to its sections over `V`.

## Main results

* `AlgebraicGeometry.isPerfect_single_of_isCoherent_of_isRegular`: a coherent module on a regular
  scheme, placed in degree zero, is perfect.

## References

* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
* [Stacks Project, Tag 066Z](https://stacks.math.columbia.edu/tag/066Z)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open AlgebraicGeometry.RingedSpace (restrictModules)

namespace AlgebraicGeometry

universe u d

attribute [local instance] HasDerivedCategory.standard

/-- The restriction of a quasi-coherent module `ℱ` to an affine open `V` is the pullback along `V ≅
Spec Γ(X, V)` of the module associated to `Γ(ℱ, V)`. -/
def restrictIsoTilde {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    (V : X.Opens) (hV : IsAffineOpen V) :
    (restrictModules X.toRingedSpace V).obj F ≅
      (Scheme.Modules.pullback hV.isoSpec.hom).obj
        ((AlgebraicGeometry.tilde.functor Γ(X, V)).obj (ModuleCat.of Γ(X, V) Γ(F, V))) :=
  letI : IsAffine V.toScheme := hV
  (AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X V).app F ≪≫
    (Scheme.Modules.restrictFunctorCongr (f := hV.isoSpec.hom ≫ hV.fromSpec) (g := V.ι)
      hV.isoSpec_hom_fromSpec).symm.app F ≪≫
    (Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app F ≪≫
    (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso
      (DCAG.Modules.tildeIsoRestrictFromSpec F hV).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app _

/-- Let `ℱ` be a quasi-coherent module of finite type and `V` an affine open with `Γ(X, V)` regular.
Then `ℱ|_V` is isomorphic in the derived category to a strictly perfect complex. -/
theorem exists_isStrictlyPerfect_restrictComplex_single {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (V : X.Opens) (hV : IsAffineOpen V) (hreg : IsRegularRing Γ(X, V)) :
    ∃ P : CochainComplex (OXMod.{u, u} (X.toRingedSpace.restrict V.isOpenEmbedding)) ℤ,
      IsStrictlyPerfect P ∧ Nonempty (DerivedCategory.Q.obj P ≅
        DerivedCategory.Q.obj (RingedSpace.restrictComplex
          ((CochainComplex.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) V)) := by
  let R : CommRingCat.{u} := Γ(X, V)
  let : IsRegularRing R := hreg
  have hfin : Module.Finite Γ(X, V) Γ(F, V) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F hV
  let M : ModuleCat.{u} R := ModuleCat.of Γ(X, V) Γ(F, V)
  have hM : DCAG.Perfect.IsPerfectModule (R := R) M :=
    ((DCAG.Perfect.isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology.{u,
      u} (R := R)).1 Γ(F, V)).mpr hfin
  obtain ⟨P₀, hP₀, ⟨e₀⟩⟩ := exists_isStrictlyPerfect_tilde_model M hM
  let eV := hV.isoSpec
  let H := Scheme.Modules.pullback eV.hom
  let : H.Additive := by infer_instance
  let : H.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction eV.hom).isLeftAdjoint
  let : PreservesFiniteColimits H := ⟨fun _ _ _ ↦ inferInstance⟩
  let : PreservesFiniteLimits H := preservesFiniteLimits_of_natIso
    (F := Scheme.Modules.restrictFunctor eV.hom) (G := H)
    (Scheme.Modules.restrictFunctorIsoPullback eV.hom)
  let G := restrictModules X.toRingedSpace V
  refine ⟨(H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P₀,
    StrictlyPerfect.isStrictlyPerfect_modulePullback eV.hom.toLRSHom.toShHom P₀ hP₀,
    ⟨?_⟩⟩
  exact (H.mapDerivedCategoryFactors.app P₀).symm ≪≫
    H.mapDerivedCategory.mapIso e₀ ≪≫
    (H.mapDerivedCategorySingleFunctor 0).app ((AlgebraicGeometry.tilde.functor R).obj M) ≪≫
    (DerivedCategory.singleFunctor
      (OXMod.{u, u} (X.toRingedSpace.restrict V.isOpenEmbedding)) 0).mapIso
        (restrictIsoTilde F V hV).symm ≪≫
    DerivedCategory.Q.mapIso ((G.mapCochainComplexSingleFunctor 0).app F).symm

/-- A coherent module on a regular scheme, placed in degree zero, is a perfect object of `D(𝒪_X)`.
See also [SGA, 6 I 5.11]. -/
theorem isPerfect_single_of_isCoherent_of_isRegular {X : Scheme.{u}} (hX : IsRegular X)
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    (F : X.Modules) [F.IsCoherent] :
    RingedSpace.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) := by
  classical
  have hqft := DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F
  have : F.IsQuasicoherent := hqft.1
  have : F.IsFiniteType := hqft.2
  refine RingedSpace.isPerfect_of_strictlyPerfect_local_models X.toRingedSpace _
    ⟨(CochainComplex.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F, ⟨Iso.refl _⟩,
      (X : Type u), (fun x ↦ ((hX x).choose.1 : X.Opens)), ?_, ?_⟩
  · exact top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, (hX y).choose_spec.1⟩
  · exact fun x ↦ exists_isStrictlyPerfect_restrictComplex_single F _ (hX x).choose.2
      (hX x).choose_spec.2

end AlgebraicGeometry
