/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Differentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.ModulesOnSites.Differentials
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of differentials

## Main definitions

* `AlgebraicGeometry.SheafOfModules.underlyingRingSheaf`: the sheaf of rings of a sheaf of
  commutative rings.
* `AlgebraicGeometry.SheafOfModules.SheafDerivation`: the derivations relative to `φ : O₁ ⟶ O₂` into
  a sheaf of modules.
* `AlgebraicGeometry.SheafOfModules.IsUniversal`: a derivation is universal if every derivation
  factors through it in exactly one way.
* `AlgebraicGeometry.SheafOfModules.moduleOfDifferentials`: the sheaf of differentials of `φ : O₁ ⟶
  O₂`.
* `AlgebraicGeometry.SheafOfModules.universalDerivation`: the universal derivation `d : O₂ ⟶ Ω`.
* `AlgebraicGeometry.SheafOfModules.sectionwiseDifferentialsSheaf`: the sheafification of `U ↦
  Ω_{O₂(U)/O₁(U)}`.
* `AlgebraicGeometry.SheafOfModules.sectionwiseDerivation`: the derivation of `O₂` into the
  sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}`.
* `AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise`: the sheaf of differentials
  is the sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}`.

## Main results

* `AlgebraicGeometry.SheafOfModules.derivationsFunctor_isCorepresentable_topCat`: the functor of
  derivations is corepresentable.
* `AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal`: the derivation `d : O₂ ⟶ Ω` is
  universal.
* `AlgebraicGeometry.SheafOfModules.sectionwiseDerivation_isUniversal`: the derivation into the
  sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}` is universal.
* `AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible`: the isomorphism
  `moduleOfDifferentialsIsoSectionwise` is compatible with the derivations.

## References

* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
* [Stacks Project, Tag 08RP](https://stacks.math.columbia.edu/tag/08RP)
* [Stacks Project, Tag 08TD](https://stacks.math.columbia.edu/tag/08TD)
-/

@[expose] public section

open CategoryTheory PresheafOfModules TopologicalSpace

universe u v w u_1

namespace AlgebraicGeometry.SheafOfModules

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The sheaf of rings of a sheaf of commutative rings. -/
noncomputable abbrev underlyingRingSheaf {X : TopCat.{u}}
    (O : TopCat.Sheaf CommRingCat.{max u v} X) :
    TopCat.Sheaf RingCat.{max u v} X :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{max u v} RingCat.{max u v})).obj O

/-- The derivations relative to `φ : O₁ ⟶ O₂` into a sheaf of modules. -/
@[ega "IV 16.5.1" "more general"]
abbrev SheafDerivation {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂)
    (M : _root_.SheafOfModules.{max u v w} (underlyingRingSheaf O₂)) :=
  PresheafOfModulesOfCommRing.Derivation' M.val φ.hom

/-- A derivation is universal if every derivation factors through it in exactly one way. -/
def IsUniversal {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} {φ : O₁ ⟶ O₂}
    {Ω : _root_.SheafOfModules.{max u v w} (underlyingRingSheaf O₂)}
    (d : SheafDerivation φ Ω) : Prop :=
  ∀ (F : _root_.SheafOfModules.{max u v w} (underlyingRingSheaf O₂))
    (D : SheafDerivation φ F),
    ∃! f : Ω ⟶ F, (d.postcomp f.val : SheafDerivation φ F) = D

/-- The functor of derivations is corepresentable. -/
instance derivationsFunctor_isCorepresentable_topCat {X : TopCat.{u}}
    (O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X) (φ : O₁ ⟶ O₂) :
    (derivationsFunctor.{w} O₁ O₂ φ).IsCorepresentable :=
  derivationsFunctor_isCorepresentable.{w} O₁ O₂ φ

/-- The sheaf of differentials of `φ : O₁ ⟶ O₂`. -/
@[stacks 08RP "the module of differentials"]
noncomputable def moduleOfDifferentials {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    _root_.SheafOfModules.{max u v w} (underlyingRingSheaf O₂) :=
  (derivationsFunctor.{w} O₁ O₂ φ).coreprX

/-- The universal derivation `d : O₂ ⟶ Ω`. -/
@[stacks 08RP "the module of differentials", ega "IV 16.3.6" "dt", ega "IV 16.5.3" "(i)"]
noncomputable def universalDerivation {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    SheafDerivation.{u, v, u_1} φ (moduleOfDifferentials.{u, v, u_1} φ) :=
  (derivationsFunctor.{u_1} O₁ O₂ φ).coreprx

/-- The derivation `d : O₂ ⟶ Ω` is universal. -/
@[stacks 08RM,
  stacks 01UR "postcomposition with the universal derivation is bijective onto the derivations",
  stacks 04BV "the factorization D = d o theta of a derivation through the universal derivation",
  ega "IV 16.5.3" "(ii)"]
theorem universalDerivation_isUniversal {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    IsUniversal.{u, v, u_1} (universalDerivation.{u, v, u_1} φ) := by
  intro F D
  let e := (derivationsFunctor.{u_1} O₁ O₂ φ).corepresentableBy
  have heq (f : moduleOfDifferentials.{u, v, u_1} φ ⟶ F) :
      e.homEquiv f =
        (universalDerivation.{u, v, u_1} φ).postcomp f.val :=
    (e.homEquiv_eq f).trans rfl
  refine ⟨e.homEquiv.symm D, ?_, ?_⟩
  · exact (heq _).symm.trans (e.homEquiv.apply_symm_apply D)
  · intro f hf
    exact e.homEquiv.injective ((heq f).trans (hf.trans (e.homEquiv.apply_symm_apply D).symm))

/-- The sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}`. -/
noncomputable abbrev sectionwiseDifferentialsSheaf {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    _root_.SheafOfModules.{max u v} (underlyingRingSheaf O₂) := by
  letI : HasSheafify (Opens.grothendieckTopology X)
      AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _
  letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective
      AddCommGrpCat.{max u v} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
      _, _, _, _, max u v} _
  exact (PresheafOfModules.sheafification.{max u v}
    (𝟙 (underlyingRingSheaf O₂).obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom)

/-- The derivation of `O₂` into the sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}`. -/
noncomputable def sectionwiseDerivation {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    SheafDerivation φ (sectionwiseDifferentialsSheaf φ) := by
  letI : HasSheafify (Opens.grothendieckTopology X)
      AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _
  letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective
      AddCommGrpCat.{max u v} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{
      _, _, _, _, max u v} _
  exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' φ.hom).postcomp
    ((PresheafOfModules.sheafificationAdjunction (J := Opens.grothendieckTopology X)
      (𝟙 (underlyingRingSheaf O₂).obj)).unit.app
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom))

/-- The derivation into the sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}` is universal. -/
theorem sectionwiseDerivation_isUniversal {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    IsUniversal (sectionwiseDerivation φ) := by
  let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u v} _
  let R := underlyingRingSheaf O₂
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom
  let S : _root_.SheafOfModules.{max u v} R := sectionwiseDifferentialsSheaf φ
  let dP := PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' φ.hom
  let η : P ⟶ (_root_.SheafOfModules.forget R).obj S :=
    (PresheafOfModules.sheafificationAdjunction (J := Opens.grothendieckTopology X)
      (𝟙 R.obj)).unit.app P
  let dS : SheafDerivation φ S := dP.postcomp η
  change IsUniversal dS
  intro F D
  let e := PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' φ.hom
  let g : P ⟶ (_root_.SheafOfModules.forget R).obj F := e.desc D
  let f : S ⟶ F := (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).symm g
  have hf : (dS.postcomp f.val : SheafDerivation φ F) = D := by
    change dP.postcomp (η ≫ f.val) = D
    have hmap : η ≫ f.val = g := by
      change PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj) f = g
      exact Equiv.apply_symm_apply _ g
    rw [hmap]
    exact e.fac D
  refine ⟨f, hf, fun f' hf' ↦
    (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).injective (e.postcomp_injective _ _ ?_)⟩
  ext U x
  exact (PresheafOfModulesOfCommRing.Derivation.congr_d hf' x).trans
    (PresheafOfModulesOfCommRing.Derivation.congr_d hf x).symm

/-- The sheaf of differentials is the sheafification of `U ↦ Ω_{O₂(U)/O₁(U)}`. -/
noncomputable def moduleOfDifferentialsIsoSectionwise {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    moduleOfDifferentials.{u, v, max u v} φ ≅
      sectionwiseDifferentialsSheaf φ := by
  let dS := sectionwiseDerivation φ
  have hS := sectionwiseDerivation_isUniversal φ
  let f := Classical.choose (universalDerivation_isUniversal φ _ dS)
  have hf := (Classical.choose_spec
    (universalDerivation_isUniversal φ _ dS)).1
  let g := Classical.choose (hS _ (universalDerivation φ))
  have hg := (Classical.choose_spec
    (hS _ (universalDerivation φ))).1
  refine ⟨f, g, ?_, ?_⟩
  · refine (universalDerivation_isUniversal φ _ (universalDerivation φ)).unique ?_ rfl
    ext U x
    exact congrArg (fun y ↦ (g.val.app U).hom y)
      (PresheafOfModulesOfCommRing.Derivation.congr_d hf x) |>.trans
        (PresheafOfModulesOfCommRing.Derivation.congr_d hg x)
  · refine (hS _ dS).unique ?_ rfl
    ext U x
    exact congrArg (fun y ↦ (f.val.app U).hom y)
      (PresheafOfModulesOfCommRing.Derivation.congr_d hg x) |>.trans
        (PresheafOfModulesOfCommRing.Derivation.congr_d hf x)

/-- The isomorphism `moduleOfDifferentialsIsoSectionwise` is compatible with the derivations. -/
@[simp]
theorem moduleOfDifferentialsIsoSectionwise_compatible {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    (universalDerivation φ).postcomp
        (moduleOfDifferentialsIsoSectionwise φ).hom.val =
      sectionwiseDerivation φ :=
  (Classical.choose_spec
    (universalDerivation_isUniversal φ _ (sectionwiseDerivation φ))).1

end AlgebraicGeometry.SheafOfModules
