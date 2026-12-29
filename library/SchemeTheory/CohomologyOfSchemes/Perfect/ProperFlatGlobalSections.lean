/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseChange
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.CechCohomologyIso
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.Schemes.ModuleGlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.ModuleValuedAlternatingComparison

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived global sections of a flat coherent module over an affine base

Let `A` be a commutative ring, `f : X ⟶ Spec A` a morphism of schemes and `F` a quasi-coherent
`𝒪_X`-module. For a finite family of affine opens covering `X` all of whose finite intersections
are again affine, this file identifies the `A`-linear alternating Čech complex
`DCAG.Cech.alternatingCechModuleComplex` with the derived global sections `RΓ(X, F)`, read as an
object of `D(A)`, and uses the identification to prove
[Stacks, Tag 07VK] (1): if moreover `A` is Noetherian, `f` is proper and `F` is coherent and flat
over `A`, then `RΓ(X, F)` is a perfect object of `D(A)`.

## Main definitions

* `…ProperFlatGlobalSections.extendedAlternatingModuleComplex`: the `Γ(X, 𝒪_X)`-linear alternating
  Čech complex of the cover, extended by zero to integer degrees.
* `…ProperFlatGlobalSections.baseAlternatingCechComplex`: its restriction of scalars, an
  `A`-linear complex which `baseAlternatingCechComplexIsoExtend` identifies with the extension by
  zero of `DCAG.Cech.alternatingCechModuleComplex`.

## Main results

* `…ProperFlatGlobalSections.alternatingCechModuleComplexIso`: restriction of scalars along
  `A ⟶ Γ(X, 𝒪_X)` carries the `Γ(X, 𝒪_X)`-linear alternating Čech complex to the `A`-linear one,
  degreewise by the identity, and likewise for the usual Čech complex
  (`cechModuleComplexIso`) and compatibly with the canonical alternating-to-usual inclusion
  (`alternatingCechModuleComplexIso_inclusion`).
* `…ProperFlatGlobalSections.homologyBaseAlternatingCechComplexIso` and
  `…ProperFlatGlobalSections.homologyDerivedGlobalSectionsOverBaseIso`: the cohomology of
  `RΓ(X, F)` is the homology of the model, and in a nonnegative degree it is `Hⁱ(X, F)`.

Clause (2) of [Stacks, Tag 07VK] — invertibility of the base-change map
`RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X_{A'}, F_{A'})` — is
`DCAG.AlgebraicGeometry.ProperFlatGlobalSections.isIso_derivedGlobalSectionsBaseChangeMap`,
proved out of the `A`-linear Čech model built here: `baseAlternatingCechComplexIsoExtend` puts it
in the shape `DCAG.Cech.cechBaseChangeData` applies to, and
`DCAG.PseudoCoherence.isIso_extendScalarsDerivedCounit_app_of_flat` is the
[Stacks, Tag 06XY] step that identifies the ordinary extension of scalars of the model with the
derived one.

## Implementation notes

**The derived-category model.** Every statement below runs under
`CategoryTheory.HasDerivedCategory.standard`, activated here as a local instance, because that is
the model the Čech-to-derived-sections comparison and the finiteness results used here are proved
at. The scheme-wide instance
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` is a different one and results proved under
the two do not unify.

**Why restriction of scalars appears, and where.** `RΓ(X, F)` is intrinsically a complex of
modules over `Γ(X, 𝒪_X)`: it is the right derived functor of
`AlgebraicGeometry.moduleGlobalSections`. Reading it over `A` is postcomposition with
`ModuleCat.restrictScalars` along `DCAG.Cech.globalRingHom f`, which is exactly the functor
appearing in `AlgebraicGeometry.globalSectionsOver_eq_moduleGlobalSections_comp`. Restriction of
scalars is exact, so it induces a functor on unbounded derived categories and commutes with the
localization functor; `derivedGlobalSectionsOverBase` is the resulting object and no comparison of
two derived functors is needed.

**Why the Γ-linear Čech complex is used and not the `A`-linear one directly.** The
Čech-to-derived-sections transformation of [Stacks, Tag 01EQ] is linear over the ring of sections
on the covered open, so the complex it compares against is the `Γ(X, 𝒪_X)`-linear one of
`DCAG.Cohomology.CechSheaf`. Its restriction of scalars is, *degreewise on the nose*, the
`A`-linear complex of `DCAG.Cech`: the two module structures on the same group of cochains are
definitionally equal, which is what `alternatingCechModuleObj_restrictScalars` records. So
termwise flatness and boundedness are imported from the `A`-linear development without any
transport, and `alternatingCechModuleComplexIso` upgrades the degreewise identity to an
isomorphism of complexes, which is the form clause (2) consumes.

**The one hypothesis that is threaded, and where it is discharged.** Pseudo-coherence needs each
`Hⁱ(X, F)` to be a finite `A`-module. That is [Stacks, Tag 02O6], equivalently the affine-base
case of [Stacks, Tag 02O5], and it is carried through the intermediate lemmas below as the `Prop`
`AlgebraicGeometry.ProperCoherentImage.HigherDirectImageIsCoherentOverAffineBase`. Those lemmas
keep it as an explicit hypothesis so that they stay usable with any witness for it, and no
`@[stacks 02O5]` or `@[stacks 02O6]` attribute is attached to anything here. At the tagged
statement `isPerfect_derivedGlobalSections` the hypothesis is **discharged**, by
`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase`, which proves
that `Prop` with no hypothesis; so [Stacks, Tag 07VK] (1) is unconditional here. The
finite-Tor-dimension half does not need it, and nothing else here is hypothetical.

**Instance synthesis around `Functor.mapHomologicalComplex`.** `ModuleCat` carries several routes
to `CategoryTheory.Limits.HasZeroMorphisms`, and the one the statements below elaborate with is
not the one instance search finds when `Functor.mapHomologicalComplex_obj_d` is applied by `rw`.
The differential identities are therefore proved by `congrArg` against the structure lemmas of
`CochainComplex.of`, which tolerates the definitional difference, rather than by rewriting.

## References

* [Stacks Project, Tag 07VK](https://stacks.math.columbia.edu/tag/07VK)
* [Stacks Project, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Restriction of scalars along the structural map preserves finite limits**: it is the
identity on the underlying abelian groups. -/
local instance preservesFiniteLimits_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) :=
  DCAG.Cohomology.CechAcyclic.preservesFiniteLimits_restrictScalars _

/-- **Restriction of scalars along the structural map preserves finite colimits**: it has a left
adjoint, extension of scalars. -/
local instance preservesFiniteColimits_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) :=
  ⟨fun _ _ _ => ⟨inferInstance⟩⟩

/-- **Restriction of scalars along the structural map preserves homology**, being exact. -/
local instance preservesHomology_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).PreservesHomology :=
  DCAG.Cohomology.CechAcyclic.preservesHomology_restrictScalars _

section Bridge

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- The differentials of the two alternating Čech complexes agree after restriction of
scalars. -/
theorem alternatingCechModuleComplex_restrictScalars_d (p : ℕ) :
    (((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (alternatingModuleComplex ⊤ U hU F)).d p (p + 1) =
      (DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1) :=
  (congrArg (fun g => (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).map g)
      (alternatingModuleComplex_d ⊤ U hU F p)).trans
    (DCAG.Cech.alternatingCechModuleComplex_d f U F p).symm

/-- **Restriction of scalars carries the `Γ(X, 𝒪_X)`-linear alternating Čech complex to the
`A`-linear one**, by the identity in each degree. -/
def alternatingCechModuleComplexIso :
    ((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (alternatingModuleComplex ⊤ U hU F) ≅
      DCAG.Cech.alternatingCechModuleComplex f U F :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro p q (rfl : p + 1 = q)
    rw [Iso.refl_hom, Iso.refl_hom, alternatingCechModuleComplex_restrictScalars_d f U hU F p]
    exact (Category.id_comp ((DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1))).trans
      (Category.comp_id ((DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1))).symm)

end Bridge

section DerivedIso

variable {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
  (F : X.Modules)

/-- The `Γ(X, 𝒪_X)`-linear alternating Čech complex, extended by zero to integer degrees. -/
def extendedAlternatingModuleComplex : CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} Γ(X, ⊤))).obj
    (alternatingModuleComplex ⊤ U hU F)

/-- The degree-`m` term of the extended complex, for a nonnegative degree. -/
def extendedAlternatingModuleComplexXIso (m : ℕ) :
    (extendedAlternatingModuleComplex U hU F).X (m : ℤ) ≅
      alternatingCochainModuleObj ⊤ U hU F m :=
  (alternatingModuleComplex ⊤ U hU F).extendXIso ComplexShape.embeddingUpNat (i := m)
    (i' := (m : ℤ)) rfl

/-- The extended complex vanishes in every negative degree. -/
theorem isZero_extendedAlternatingModuleComplex_X_of_neg (p : ℤ) (hp : p < 0) :
    IsZero ((extendedAlternatingModuleComplex U hU F).X p) :=
  (alternatingModuleComplex ⊤ U hU F).isZero_extend_X ComplexShape.embeddingUpNat p
    (fun m (hm : (m : ℤ) = p) => by omega)

end DerivedIso

section OverBase

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- The `A`-linear model: restriction of scalars of the extended alternating Čech complex of
`Γ(X, 𝒪_X)`-modules. Its degree-`m` term is the degree-`m` term of
`DCAG.Cech.alternatingCechModuleComplex` for every `m : ℕ`, by
`alternatingCechModuleObj_restrictScalars`. -/
def baseAlternatingCechComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (extendedAlternatingModuleComplex U hU F)

/-- In a nonnegative degree the `A`-linear model is the corresponding term of the `A`-linear
alternating Čech complex of `DCAG.Cech`. -/
def baseAlternatingCechComplexXIso (m : ℕ) :
    (baseAlternatingCechComplex f U hU F).X (m : ℤ) ≅
      (DCAG.Cech.alternatingCechModuleComplex f U F).X m :=
  (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapIso
    (extendedAlternatingModuleComplexXIso U hU F m)

/-- The `A`-linear model vanishes in negative degrees. -/
theorem isZero_baseAlternatingCechComplex_X_of_neg (p : ℤ) (hp : p < 0) :
    IsZero ((baseAlternatingCechComplex f U hU F).X p) :=
  (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).map_isZero
    (isZero_extendedAlternatingModuleComplex_X_of_neg U hU F p hp)

/-- The `A`-linear model is concentrated in nonnegative degrees. -/
instance isStrictlyGE_baseAlternatingCechComplex :
    CochainComplex.IsStrictlyGE (baseAlternatingCechComplex f U hU F) 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 (isZero_baseAlternatingCechComplex_X_of_neg f U hU F)

/-- **The `A`-linear model vanishes above the number of members of the cover.** -/
theorem isZero_baseAlternatingCechComplex_X_of_card_le [Fintype I] (p : ℤ)
    (hp : (Fintype.card I : ℤ) ≤ p) : IsZero ((baseAlternatingCechComplex f U hU F).X p) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  have : Subsingleton (DCAG.Cech.alternatingCechModuleObj f U F m) :=
    DCAG.Cech.subsingleton_alternatingSubmodule f U F (by exact_mod_cast hp)
  refine IsZero.of_iso ?_ (baseAlternatingCechComplexXIso f U hU F m)
  rw [DCAG.Cech.alternatingCechModuleComplex_X]
  exact ModuleCat.isZero_of_subsingleton _

/-- The `A`-linear model is concentrated in degrees at most the cardinality of the index type. -/
instance isStrictlyLE_baseAlternatingCechComplex [Fintype I] :
    CochainComplex.IsStrictlyLE (baseAlternatingCechComplex f U hU F)
      (Fintype.card I : ℤ) :=
  (CochainComplex.isStrictlyLE_iff _ _).2 fun p hp =>
    isZero_baseAlternatingCechComplex_X_of_card_le f U hU F p hp.le

/-- **The `A`-linear model is the extension by zero of the `A`-linear alternating Čech complex
of `DCAG.Cech`.** Restriction of scalars commutes with extension by zero
(`DCAG.DerivedIndexing.mapExtendIso`), and on the `ℕ`-indexed complexes the two developments
agree by `alternatingCechModuleComplexIso`. -/
def baseAlternatingCechComplexIsoExtend :
    baseAlternatingCechComplex f U hU F ≅
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).obj
        (DCAG.Cech.alternatingCechModuleComplex f U F) :=
  (@DCAG.DerivedIndexing.mapExtendIso ℕ ℤ (ComplexShape.up ℕ) (ComplexShape.up ℤ)
      (ModuleCat.{u} Γ(X, ⊤)) (ModuleCat.{u} A) _ _ _ _ _ _
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) inferInstance
      ComplexShape.embeddingUpNat (alternatingModuleComplex ⊤ U hU F)).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapIso
      (alternatingCechModuleComplexIso f U hU F)

end OverBase

section Finiteness

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- **In a nonnegative degree the homology of the `A`-linear model is the cohomology of `F`.**
Restriction of scalars is exact, extension by zero does not change homology, the alternating Čech
complex computes Čech cohomology ([Stacks, Tag 01FM]) and a cover with affine intersections
computes sheaf cohomology ([Stacks, Tag 01XD]). -/
def homologyBaseAlternatingCechComplexIso [LinearOrder I] [F.IsQuasicoherent]
    (haff : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k))) (m : ℕ) :
    (baseAlternatingCechComplex f U hU F).homology (m : ℤ) ≅
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived m).obj F) :=
  ShortComplex.mapHomologyIso ((extendedAlternatingModuleComplex U hU F).sc (m : ℤ))
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) ≪≫
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapIso
      ((alternatingModuleComplex ⊤ U hU F).extendHomologyIso ComplexShape.embeddingUpNat
          (j := m) (j' := (m : ℤ)) rfl ≪≫
        alternatingCechHomologyModuleIso ⊤ U hU F m ≪≫
        (DCAG.Cohomology.CechIso.cechHomologyIsoRightDerived X ⊤ U hU haff F m).symm)

end Finiteness

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections

end
