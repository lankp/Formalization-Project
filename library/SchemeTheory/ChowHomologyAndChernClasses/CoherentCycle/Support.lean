/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Divisors.Reflexive.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CommutativeAlgebra.Support.Finite

/-!
# The support of a coherent sheaf and its irreducible components

Let `X` be a locally Noetherian scheme and `F` a coherent `𝒪_X`-module. The support of `F` is
closed, so it carries a canonical reduced closed subscheme structure, and three facts about its
irreducible components are what make the cycle of a coherent sheaf well defined:

* the components form a locally finite family in `X`;
* at the generic point of a component the stalk of `F` has finite length over the local ring of
  `X`, so its length is an integer;
* when `X` lies over the base scheme of chapter 42 and the support has delta-dimension at most
  `k`, a point of the support of delta-dimension `k` is the generic point of a component.

## Main results

* `DCAG.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp` — Stacks 02QW (2).

## Implementation notes

The support is `SheafOfModules.supp`, a subset of `X`; its irreducible components are taken for
the subspace topology and mapped back into `X` by `Subtype.val` whenever a statement needs to be
read in the ambient scheme. Local finiteness is therefore the purely topological
`AlgebraicGeometry.locallyFinite_image_irreducibleComponents_of_isLocallyNoetherianSpace`
applied to the inclusion of the support, with no recourse to the subscheme structure.

Finiteness of the length in (2) is Stacks 00L5: the stalk is a finite module over a Noetherian
local ring whose support is the closed point alone. That the support is the closed point alone
uses that the points of `X` specializing to `ξ` are the primes of `𝒪_{X,ξ}`, in the form of
`AlgebraicGeometry.Scheme.range_fromSpecStalk`, together with the fact that no point of the
support other than `ξ` itself generizes the generic point of a component.

## References

* [Stacks Project, Tag 00L5](https://stacks.math.columbia.edu/tag/00L5)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 02QW](https://stacks.math.columbia.edu/tag/02QW)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 0BE1](https://stacks.math.columbia.edu/tag/0BE1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- A coherent sheaf of modules on a scheme is of finite type.

This is the first field of `SheafOfModules.IsCoherent`, restated for a
`AlgebraicGeometry.Scheme.Modules`. Instance search cannot supply it there: the ring sheaf of a
scheme is written through `TopCat.Sheaf`, and matching that against the implicit arguments of
`SheafOfModules.IsFiniteType` needs an unfolding that instance search does not perform. -/
theorem isFiniteType_of_isCoherent (F : X.Modules) [F.IsCoherent] : F.IsFiniteType :=
  SheafOfModules.IsCoherent.isFiniteType

/-- A point of a subspace `T` generizing the generic point of an irreducible component of `T` is
that generic point: it lies in the component by maximality, and specialization is antisymmetric
on a `T0` space. -/
public theorem eq_of_specializes_of_isGenericPoint_component {T : Type u} [TopologicalSpace T]
    [T0Space T] {S : Set T} {C : Set S} (hC : C ∈ irreducibleComponents S) {ξ η : T}
    (hξ : IsGenericPoint ξ (Subtype.val '' C)) (hη : η ∈ S) (hηξ : η ⤳ ξ) : η = ξ := by
  have hsub : C ⊆ closure ({(⟨η, hη⟩ : S)} : Set S) := by
    intro z hz
    rw [closure_subtype]
    simp only [Set.image_singleton]
    exact (hηξ.trans (hξ.specializes ⟨z, hz, rfl⟩)).mem_closure
  have hmem : (⟨η, hη⟩ : S) ∈ C :=
    hC.2 isIrreducible_singleton.closure hsub (subset_closure (Set.mem_singleton _))
  exact (hηξ.antisymm (hξ.specializes ⟨_, hmem, rfl⟩)).eq

/-- A point of `Spec 𝒪_{X,ξ}` is carried by `fromSpecStalk` to a generization of `ξ`. -/
private theorem fromSpecStalk_specializes (ξ : X) (p : PrimeSpectrum (X.presheaf.stalk ξ)) :
    X.fromSpecStalk ξ p ⤳ ξ :=
  (Scheme.range_fromSpecStalk (x := ξ)).subset ⟨p, rfl⟩

/-- A prime of the local ring `𝒪_{X,ξ}` in the support of the stalk `F_ξ` is carried by
`Spec 𝒪_{X,ξ} ⟶ X` to a point of the support of `F`. A section whose germ at `ξ` is not killed
by that prime is, on a small enough affine neighbourhood of the image point, a section with
nonzero image in the localization there. -/
theorem mem_supp_fromSpecStalk_of_mem_support (F : X.Modules) [F.IsQuasicoherent] (ξ : X)
    (p : PrimeSpectrum (X.presheaf.stalk ξ))
    (hp : p ∈ Module.support (X.presheaf.stalk ξ) (F.presheaf.stalk ξ)) :
    X.fromSpecStalk ξ p ∈ SheafOfModules.supp F := by
  classical
  set η : X := X.fromSpecStalk ξ p with hηdef
  have hηξ : η ⤳ ξ := fromSpecStalk_specializes ξ p
  by_contra hmem
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp hp
  obtain ⟨U, hξU, hU', s, rfl⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens F.presheaf ξ m
  have hU : IsAffineOpen U := hU'
  have hηU : η ∈ U := hηξ.mem_open U.isOpen hξU
  have hnot : hU.primeIdealOf ⟨η, hηU⟩ ∉ Module.support Γ(X, U) Γ(F, U) := by
    rw [Scheme.Modules.mem_support_sections_iff_mem_supp F ⟨U, hU⟩ η hηU]
    exact hmem
  obtain ⟨a, ha, has⟩ := Module.notMem_support_iff'.mp hnot s
  have hηa : η ∈ X.basicOpen a := by
    have ha' : hU.primeIdealOf ⟨η, hηU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a := by
      rw [hU.fromSpec_preimage_basicOpen]
      exact ha
    change hU.fromSpec (hU.primeIdealOf ⟨η, hηU⟩) ∈ X.basicOpen a at ha'
    simpa only [hU.fromSpec_primeIdealOf] using ha'
  have hagerm : X.presheaf.germ U ξ hξU a ∉ p.asIdeal := by
    have hpre : p ∈ (X.fromSpecStalk ξ) ⁻¹ᵁ X.basicOpen a := hηa
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hξU, IsAffineOpen.fromSpecStalk,
      Scheme.Hom.comp_preimage, hU.fromSpec_preimage_basicOpen] at hpre
    exact hpre
  refine hm (X.presheaf.germ U ξ hξU a) hagerm ?_
  calc
    _ = F.presheaf.germ U ξ hξU (a • s) :=
      (PresheafOfModules.germ_smul (R := X.presheaf) F.val ξ U hξU a s).symm
    _ = 0 := by rw [has, map_zero]

/-- The stalk of a coherent sheaf at `x` has finite length if every prime of `𝒪_{X,x}` in its
support is carried by `fromSpecStalk` to `x` itself and the stalk is nonzero. -/
private theorem isFiniteLength_stalk_of_fromSpecStalk_eq [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (x : X) [Nontrivial (F.presheaf.stalk x)]
    (h : ∀ p ∈ Module.support (X.presheaf.stalk x) (F.presheaf.stalk x),
      X.fromSpecStalk x p = x) :
    IsFiniteLength (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  have := isFiniteType_of_isCoherent F
  have : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  have hfin : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    _root_.SheafOfModules.finite_stalk X.sheaf F x
  refine (support_point (R := X.presheaf.stalk x) (M := F.presheaf.stalk x)).mp
    (Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_))
  · refine Set.mem_singleton_iff.mpr ((X.fromSpecStalk x).isEmbedding.injective ?_)
    rw [Scheme.fromSpecStalk_closedPoint]
    exact h p hp
  · rw [Set.mem_singleton_iff.mp hp]
    exact IsLocalRing.closedPoint_mem_support _ _

/-- **Stacks 02QW (2).** At the generic point of an irreducible component of its support, the
stalk of a coherent sheaf on a locally Noetherian scheme has finite length over the local ring
of the scheme. -/
@[stacks 02QW "part (2): finite stalk length", ega "IV 4.7.7" "partial", sga "6 X 1.1.2" "partial"]
theorem isFiniteLength_stalk_of_isGenericPoint_component_supp [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent]
    (Z : irreducibleComponents (SheafOfModules.supp F : Set X)) (ξ : X)
    (hξ : IsGenericPoint ξ (Subtype.val '' Z.1 : Set X)) :
    IsFiniteLength (X.presheaf.stalk ξ) (F.presheaf.stalk ξ) := by
  have := isFiniteType_of_isCoherent F
  have hξsupp : ξ ∈ SheafOfModules.supp F := by
    obtain ⟨z, hz, hzξ⟩ := hξ.mem
    exact hzξ ▸ z.2
  have : Nontrivial (F.presheaf.stalk ξ) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk F ξ).mp hξsupp
  have : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  exact isFiniteLength_stalk_of_fromSpecStalk_eq F ξ fun p hp ↦
    eq_of_specializes_of_isGenericPoint_component Z.2 hξ
      (mem_supp_fromSpecStalk_of_mem_support F ξ p hp) (fromSpecStalk_specializes ξ p)

end DCAG.Chow
