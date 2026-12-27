/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedCategory
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardHigherDirectImages
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.LimitPerfectObjects
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianSpaces

/-!
# The categories of GL26 §2.2 over an algebraic space

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
§2.2 (`sec:preliminaries_stacks`), subsections `sec:prelim_stacks_categories` and
`sec:preliminaries_stacks_support`: for an algebraic space `X` over a base scheme, the
unbounded derived category `D(X) = D(𝒪_X)` of `𝒪_X`-modules on the small étale site, and
its full subcategories `D_qc(X)`, `D^b_qc(X)`, `D^-_coh(X)`, `D^b_coh(X)`, `Perf(X)` and
`D_{qc,Z}(X)`, together with the support of an object.

The definitions are in `FourierMukai/AlgebraicSpace/DerivedCategory/Defs.lean`, which this file
imports; they are built from AxiomMath's (the import list
`scripts/axiommath/spaces-imports.txt`), and each is compared with its source in
`results/AXIOMMATH_MAP.md`, A.0 and A.3.  This file proves their first properties.

## The model

The base is fixed once and for all: `B : BigFppfSite.{u}` (Stacks 021R), a scheme `S`
with `hS : B.Contains S`, and algebraic spaces are objects of `AlgebraicSpaces B S hS`
(Stacks 025Y, 02X2).  `D X` is AxiomMath's canonical model of `D(𝒪_X)`
(`results/AXIOMMATH_MAP.md`, A.0): the derived category, at `HasDerivedCategory.standard`, of the
sheaves of modules over the structure sheaf of the small étale ringed topos of `X`.  It is
written in the spelling `SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)` in
which AxiomMath states `Lf^*`, `Rf_*`, `⊗^L` and `Lf^* ⊣ Rf_*`; it is definitionally the
spelling `DerivedCategory (Modules.{u, u} B S hS X.1 X.2)` in which `D_QCoh`, `Perf` and
support are stated (`D_eq_derivedModules` below), the categories of modules being identified by
`AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf`.

## Notation

* `D X`: `D(𝒪_X)`.
* `Dqc X`: `D_qc(X)`, objects whose cohomology sheaves are all quasi-coherent (Stacks
  06UP/071X); `Dqc X` *as a property* is AxiomMath's `QcohDerived`, and its full
  subcategory is AxiomMath's `QuasicoherentDerivedCategory` (`Dqc_fullSubcategory_eq`).
* `Dbqc X`: `D^b_qc(X)`; `DminusCoh X`: `D^-_coh(X)`; `DbCoh X`: `D^b_coh(X)`;
  `Perf X`: `Perf(X)` (Stacks 08G5); `IsPseudoCoherent X` (Stacks 08FT).
* `supp X E`: the support `⋃ⱼ Supp Hʲ(E) ⊆ |X|`; `DqcSupported X T`: `D_{qc,T}(X)`.

## Rendering

* GL26 takes `Perf(X)`, `D^b_coh(X)`, … as subcategories of `D_qc(X)`.  `Perf X` is
  AxiomMath's perfectness on all of `D(𝒪_X)`; perfect objects lie in `D_qc` (AxiomMath's
  `qcohDerived_of_isPerfect_derivedCategoryB`), so the two agree.
  `DbCoh X` and `DminusCoh X` include `D_qc` membership explicitly.
* `D^b_coh(X)`: the bounded pseudo-coherent objects of `D_qc(X)` (GL26 §2.2, for Noetherian `X`);
  `DbCoh X` is defined so for every `X`.  `D^-_coh(X)` is the bounded-above objects of `D_qc(X)`
  with coherent cohomology sheaves; on a Noetherian space the two readings of `D^b_coh` agree
  (Stacks 08IK).
* "Coherent" is `IsQuasicoherentOnSite ∧ IsCoherentOnSite` (Stacks 03DL(6), 03DL(8)), the two
  fields of AxiomMath's class `AlgebraicGeometry.Space.IsCoherent` (Stacks 07UA).

## References

* [GL26, §2.2]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `D X` is AxiomMath's `DerivedCategory (Modules.{u, u} B S hS X.1 X.2)`: the derived category,
at `HasDerivedCategory.standard`, of the categories of modules identified by
`AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf`. -/
theorem D_eq_derivedModules (X : AlgebraicSpaces B S hS) :
    D B S hS X = DerivedCategory (Modules.{u, u} B S hS X.1 X.2) := rfl

variable {B S hS}

/-- The full subcategory of `Dqc X` is AxiomMath's `QuasicoherentDerivedCategory`. -/
theorem Dqc_fullSubcategory_eq (X : AlgebraicSpaces B S hS) :
    (Dqc X).FullSubcategory = Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := rfl

/-- Pseudo-coherence (Stacks 08FT) is invariant under isomorphism in `D(𝒪_X)`. -/
theorem isPseudoCoherent_of_iso {X : AlgebraicSpaces B S hS} {E F : D B S hS X} (e : E ≅ F)
    (h : IsPseudoCoherent X E) : IsPseudoCoherent X F := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := h
  exact ⟨K, hK, ⟨Iso.trans (C := D B S hS X) eK e⟩⟩

/-- "`E` is supported on `T`" (AxiomMath's `CohomologySupportedOn`, Stacks 08GF) is
`supp E ⊆ T`. -/
theorem cohomologySupportedOn_iff_supp_subset (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (E : D B S hS X) :
    Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T E ↔ supp X E ⊆ T :=
  Set.iUnion_subset_iff.symm

/-! ### An algebraic space exists -/

/-- The base scheme `S` as an object of the big fppf site over itself: the terminal object
`Over.mk (𝟙 _)`.  An abbreviation, so that the lemmas on that terminal object apply to it. -/
abbrev baseObject (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    BigFppfOver B S hS :=
  Over.mk (𝟙 (B.obj hS))

/-- The scheme underlying `baseObject B S hS` is `S`, hence affine when `S` is. -/
instance isAffine_baseObject (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    [IsAffine S] : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObject B S hS)) :=
  inferInstanceAs (IsAffine S)

/-- The base scheme `S` as an algebraic space over itself: the representable presheaf of the
identity of `S` in `(Sch/S)_fppf` (AxiomMath's `yonedaSpace`, Stacks 025Z). -/
abbrev baseSpace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (baseObject B S hS)

instance (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Nonempty (AlgebraicSpaces B S hS) :=
  ⟨baseSpace B S hS⟩

/-! ### Zero objects lie in the subcategories -/

section Zero

open CategoryTheory.Limits Opposite ZeroObject

variable {X : AlgebraicSpaces B S hS}

/-- The cohomology sheaves of a zero object are zero. -/
theorem isZero_homology_of_isZero {E : D B S hS X} (hE : IsZero E) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj E) :=
  (DerivedCategory.homologyFunctor _ n).map_isZero hE

/-- A zero object of `D(𝒪_X)` lies in `D_qc(X)`. -/
theorem Dqc_of_isZero {E : D B S hS X} (hE : IsZero E) : Dqc X E :=
  fun n ↦ SheafOfModules.IsQuasicoherentOnSite.of_isZero (isZero_homology_of_isZero hE n)

/-- A zero object of `D(𝒪_X)` lies in `D^b_qc(X)`. -/
theorem Dbqc_of_isZero {E : D B S hS X} (hE : IsZero E) : Dbqc X E :=
  ⟨DerivedCategoryB.isBounded_of_isZero hE, Dqc_of_isZero hE⟩

/-- A zero complex is strictly perfect (Stacks 08FL). -/
theorem isStrictlyPerfect_of_isZero {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {P : CochainComplex (SheafOfModules.{u} R) ℤ} (hP : IsZero P) :
    IsStrictlyPerfect R P where
  bounded := by
    convert Set.finite_empty
    ext i
    simpa using (HomologicalComplex.eval _ _ i).map_isZero hP
  termDirectSummand i := by
    rw [isDirectSummandOfFiniteFree_iff_free]
    exact ⟨0, 0, 0, ((HomologicalComplex.eval _ _ i).map_isZero hP).eq_of_src _ _⟩

/-- The zero map from the zero complex to the restriction of the zero complex of
`𝒪_X`-modules to a slice is an isomorphism. -/
theorem isIso_zero_restrictComplex_zero (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    IsIso (0 : (0 : CochainComplex (SheafOfModules.{u}
        ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          V)) ℤ) ⟶ (smallEtaleRingedSite B S hS X.1 X.2).restrictComplex
            (0 : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) V) :=
  isIso_of_source_target_iso_zero _ (isZero_zero _).isoZero
    (Functor.map_isZero _ (isZero_zero _)).isoZero

/-- The covering sieve used for the zero complex: the maximal one. -/
theorem generate_top_mem (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Sieve.generate (⊤ : Presieve U) ∈ (smallEtaleRingedSite B S hS X.1 X.2).J U := by
  rw [Sieve.generate_top]
  exact GrothendieckTopology.top_mem _ _

/-- **A zero object of `D(X)` is pseudo-coherent** (Stacks 08FT). -/
theorem IsPseudoCoherent_of_isZero {E : D B S hS X} (hE : IsZero E) : IsPseudoCoherent X E :=
  ⟨0, fun _ U ↦ ⟨⊤, generate_top_mem U, fun V _ _ ↦
    ⟨0, isStrictlyPerfect_of_isZero (isZero_zero _), 0,
      have := isIso_zero_restrictComplex_zero V
      ⟨fun _ _ ↦ inferInstance, inferInstance⟩⟩⟩,
    ⟨(DerivedCategory.Q.map_isZero (isZero_zero _)).iso hE⟩⟩

/-- A zero object of `D(𝒪_X)` lies in `D^b_coh(X)`. -/
theorem DbCoh_of_isZero {E : D B S hS X} (hE : IsZero E) : DbCoh X E :=
  ⟨Dbqc_of_isZero hE, IsPseudoCoherent_of_isZero hE⟩

end Zero

end FourierMukai.AlgebraicSpace
