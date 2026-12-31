/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Reflexive.Basic
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The support of a coherent module at its generic points

At the generic point of an irreducible component of its support, the stalk of a coherent module on a
locally Noetherian scheme has finite length.

## Main results

* `DCAG.Chow.isFiniteType_of_isCoherent`: a coherent sheaf of modules on a scheme is of finite type.
* `DCAG.Chow.eq_of_specializes_of_isGenericPoint_component`: a point of a subspace `T` generizing
  the generic point of an irreducible component of `T` is that generic point: it lies in the
  component by maximality, and specialization is antisymmetric on a `T0` space.
* `DCAG.Chow.mem_supp_fromSpecStalk_of_mem_support`: a prime of the local ring `𝒪_{X,ξ}` in the
  support of the stalk `F_ξ` is carried by `Spec 𝒪_{X,ξ} ⟶ X` to a point of the support of `F`.
* `DCAG.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp`: at the generic point of an
  irreducible component of its support, the stalk of a coherent sheaf on a locally Noetherian scheme
  has finite length over the local ring of the scheme.

## References

* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- A coherent sheaf of modules on a scheme is of finite type. -/
theorem isFiniteType_of_isCoherent (F : X.Modules) [F.IsCoherent] : F.IsFiniteType :=
  SheafOfModules.IsCoherent.isFiniteType

/-- A point of a subspace `T` generizing the generic point of an irreducible component of `T` is
that generic point: it lies in the component by maximality, and specialization is antisymmetric on a
`T0` space. -/
theorem eq_of_specializes_of_isGenericPoint_component {T : Type u} [TopologicalSpace T]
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
`Spec 𝒪_{X,ξ} ⟶ X` to a point of the support of `F`. -/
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
  have : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have hfin : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    _root_.SheafOfModules.finite_stalk X.sheaf F x
  refine (support_eq_closedPoint_iff_isFiniteLength (R := X.presheaf.stalk x)
    (M := F.presheaf.stalk x)).mp
    (Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_))
  · refine Set.mem_singleton_iff.mpr ((X.fromSpecStalk x).isEmbedding.injective ?_)
    rw [Scheme.fromSpecStalk_closedPoint]
    exact h p hp
  · rw [Set.mem_singleton_iff.mp hp]
    exact IsLocalRing.closedPoint_mem_support _ _

/-- At the generic point of an irreducible component of its support, the stalk of a coherent sheaf
on a locally Noetherian scheme has finite length over the local ring of the scheme. -/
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
  have : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  exact isFiniteLength_stalk_of_fromSpecStalk_eq F ξ fun p hp ↦
    eq_of_specializes_of_isGenericPoint_component Z.2 hξ
      (mem_supp_fromSpecStalk_of_mem_support F ξ p hp) (fromSpecStalk_specializes ξ p)

end DCAG.Chow
