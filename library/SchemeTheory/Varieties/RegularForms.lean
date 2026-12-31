/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.KrullDimension
public import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue
public import SchemeTheory.PropertiesOfSchemes.StalkFreeOfLocallyFree
public import SchemeTheory.Varieties.RegularForms.Defs
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
import Preliminaries.SheavesOfModules.LocallyFree
import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
import SchemeTheory.Varieties.Defs.Dimension.Trdeg
import SchemeTheory.Varieties.Smooth.SmoothLocus

/-!
# Differential forms at a regular point of a variety

Let `Z` be an integral scheme of finite type over a perfect field `k`.  Its local rings and its
function field are `k`-algebras.

## Main results

* `AlgebraicGeometry.Scheme.trdeg_functionField_eq`: the transcendence degree of the function field
  is the dimension.
* `AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField`: so is the dimension of its
  module of differentials, which is finite, and the forms of top degree have dimension one.
* `AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk`: at a
  regular point, the forms of top degree of the local ring are free of rank one, and they embed into
  those of the function field.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
-/

@[expose] public section

open CategoryTheory DCAG.RelativeDifferentialStalkMap

universe u

/-- An isomorphism of `k`-algebras preserves the freeness and the rank of the module of
differentials. -/
private theorem free_and_finrank_kaehlerDifferential_of_algEquiv {k R R' : Type*} [CommRing k]
    [CommRing R] [Nontrivial R] [Algebra k R] [CommRing R'] [Algebra k R'] (e : R ≃ₐ[k] R')
    [Module.Free R Ω[R⁄k]] :
    Module.Free R' Ω[R'⁄k] ∧ Module.finrank R' Ω[R'⁄k] = Module.finrank R Ω[R⁄k] := by
  let : Algebra R R' := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Nontrivial R' := e.injective.nontrivial
  have : IsLocalization (⊥ : Submonoid R) R' := .of_le_isUnit_of_bijective (by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submonoid.mem_bot.mp hx, map_one]
    exact isUnit_one) e.bijective
  let b := Module.Free.chooseBasis R Ω[R⁄k]
  let b' := b.ofIsLocalizedModule R' ⊥ (KaehlerDifferential.map k k R R')
  exact ⟨.of_basis b', by
    rw [Module.finrank_eq_nat_card_basis b, Module.finrank_eq_nat_card_basis b']⟩

namespace AlgebraicGeometry.Scheme

section Field

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- The map from the local ring at a point to the function field is `k`-linear. -/
theorem isScalarTower_algebraStalkOfField [IrreducibleSpace Z] (z : Z) :
    letI := algebraStalkOfField k f z
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    IsScalarTower k (Z.presheaf.stalk z) Z.functionField := by
  let := algebraStalkOfField k f z
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  have h : fieldToStalk f z ≫ Z.presheaf.stalkSpecializes
      ((genericPoint_spec Z).specializes trivial) = fieldToStalk f (genericPoint Z) := by
    simp only [fieldToStalk, Category.assoc]
    exact congrArg (_ ≫ f.appTop ≫ ·) (Z.presheaf.germ_stalkSpecializes
      (U := ⊤) (y := z) trivial ((genericPoint_spec Z).specializes trivial))
  exact .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h).symm

/-- **Notation 4.1** (`not:differentials`), the transcendence degree: for an integral scheme locally
of finite type over a field `k`, of dimension `d`, the transcendence degree of the function field
over `k` is `d` [Stacks, Tag 0A21]. -/
@[paper Lan26n "not:differentials" "the transcendence degree"]
theorem trdeg_functionField_eq [IsIntegral Z] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Algebra.trdeg k Z.functionField = d := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k (Z.residueField (genericPoint Z)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Z.Γevaluation (genericPoint Z)).hom.toAlgebra
  have h := topologicalKrullDim_eq_trdeg_residueField k Z f (genericPoint Z) (genericPoint_spec Z)
  have e : Algebra.trdeg k Z.functionField = Algebra.trdeg k (Z.residueField (genericPoint Z)) :=
    (AlgEquiv.ofRingEquiv (f := genericResidueEquiv Z) fun a ↦ rfl).trdeg_eq
  rw [e]
  rw [hd] at h
  exact Cardinal.toENat_eq_natCast.mp (by exact_mod_cast h.symm)

/-- The homomorphism from `k` to a local ring of `Z` factors through the local ring of `Spec k`. -/
private theorem isScalarTower_stalkMap (z : Z) :
    letI := algebraStalkOfField k f z
    letI : Algebra k ((Spec (.of k)).presheaf.stalk (f z)) :=
      StructureSheaf.stalkAlgebra k (f z : PrimeSpectrum k)
    letI := (f.stalkMap z).hom.toAlgebra
    IsScalarTower k ((Spec (.of k)).presheaf.stalk (f z)) (Z.presheaf.stalk z) := by
  let := algebraStalkOfField k f z
  let : Algebra k ((Spec (.of k)).presheaf.stalk (f z)) :=
    StructureSheaf.stalkAlgebra k (f z : PrimeSpectrum k)
  let := (f.stalkMap z).hom.toAlgebra
  refine .of_algebraMap_eq' ?_
  change (fieldToStalk f z).hom = (((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f z) trivial) ≫ f.stalkMap z).hom
  rw [Category.assoc, Scheme.Hom.germ_stalkMap (f := f) (U := ⊤) (x := z) (hx := by simp)]
  rfl

/-- The differentials of a local ring of `Z` over the field `k` map bijectively to its differentials
over the local ring of `Spec k` [Stacks, Tag 00RT]. -/
theorem exists_kaehlerDifferentialStalkEquiv (z : Z) :
    letI := algebraStalkOfField k f z
    letI := (f.stalkMap z).hom.toAlgebra
    ∃ e : Ω[Z.presheaf.stalk z⁄k] ≃ₗ[Z.presheaf.stalk z]
        Ω[Z.presheaf.stalk z⁄(Spec (.of k)).presheaf.stalk (f z)],
      ∀ a, e (KaehlerDifferential.D k _ a) =
        KaehlerDifferential.D ((Spec (.of k)).presheaf.stalk (f z)) _ a := by
  let := algebraStalkOfField k f z
  let p : PrimeSpectrum k := f z
  let R := (Spec (.of k)).presheaf.stalk (f z)
  let : Algebra k R := StructureSheaf.stalkAlgebra k p
  let : Algebra R (Z.presheaf.stalk z) := (f.stalkMap z).hom.toAlgebra
  have : IsScalarTower k R (Z.presheaf.stalk z) := isScalarTower_stalkMap k f z
  have : IsLocalization.AtPrime R p.asIdeal := StructureSheaf.IsLocalization.to_stalk k p
  exact ⟨.ofBijective (KaehlerDifferential.map k R _ _)
    (omega_localization_base k _ p.asIdeal.primeCompl R),
    fun a ↦ KaehlerDifferential.map_D k R _ _ a⟩

/-- The fibre of a scheme over a field is the scheme itself, so its dimension at a point is the
dimension of the scheme if this is irreducible. -/
private theorem topologicalKrullDimAt_fiber_eq [IrreducibleSpace Z] [LocallyOfFiniteType f]
    (z : Z) : topologicalKrullDimAt (f.fiber (f z)) (f.asFiber z) = topologicalKrullDim Z := by
  have huniv : f ⁻¹' {f z} = Set.univ := Set.eq_univ_of_forall fun x ↦
    (Subsingleton.elim (α := PrimeSpectrum k) (f x) (f z) : f x = f z)
  let e : f.fiber (f z) ≃ₜ Z := (f.fiberHomeo (f z)).trans
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ Z))
  have : IrreducibleSpace (f.fiber (f z)) := e.symm.surjective.irreducibleSpace e.symm.continuous
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f z)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
    ((Spec (.of k)).residueField (f z)) (f.fiber (f z))
    (f.fiberToSpecResidueField (f z)) (f.asFiber z)]
  exact IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph

/-- The differentials of the local rings of a smooth irreducible scheme of dimension `d` over a
field are free of rank `d` [Stacks, Tag 02G1]. -/
private theorem free_and_finrank_kaehlerDifferential_stalk_of_smooth [IrreducibleSpace Z] [Smooth f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z) :
    letI : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    Module.Free (Z.presheaf.stalk z) Ω[Z.presheaf.stalk z⁄k] ∧
      Module.finrank (Z.presheaf.stalk z) Ω[Z.presheaf.stalk z⁄k] = d := by
  classical
  let : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
  let R := (Spec (.of k)).presheaf.stalk (f z)
  let : Algebra R (Z.presheaf.stalk z) := algebraStalkMap f z
  obtain ⟨e, -⟩ := exists_kaehlerDifferentialStalkEquiv k f z
  have hf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := Z.ringCatSheaf)
    f.relativeDifferentials := f.isFiniteLocallyFree_relativeDifferentials
  obtain ⟨q, hq, -⟩ := hf.exists_isFiniteLocallyFreeData
  have : _root_.SheafOfModules.IsLocallyFree.{u, u, u} f.relativeDifferentials := ⟨q, hq⟩
  have hfree := DCAG.StalkFreeBridge.free_stalk_of_isLocallyFree.{u} f.relativeDifferentials z
  have hrank := finrank_stalk_relativeDifferentials_eq_fiberDimensionAt f z
  rw [topologicalKrullDimAt_fiber_eq, hd] at hrank
  let e' := relativeDifferentialsStalkKaehlerEquiv f z
  refine ⟨(hfree.of_equiv e').of_equiv e.symm, ?_⟩
  rw [e.finrank_eq]
  refine e'.finrank_eq.symm.trans ?_
  exact_mod_cast hrank

/-- Let `Z` be irreducible of dimension `d` over a field and smooth on a neighbourhood `U` of a
point.  Then the differentials of the local ring at the point are free of rank `d`. -/
theorem free_and_finrank_kaehlerDifferential_stalk_of_smooth_restrict [IrreducibleSpace Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z) {U : Z.Opens}
    (hz : z ∈ U) [Smooth (U.ι ≫ f)] :
    letI : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    Module.Free (Z.presheaf.stalk z) Ω[Z.presheaf.stalk z⁄k] ∧
      Module.finrank (Z.presheaf.stalk z) Ω[Z.presheaf.stalk z⁄k] = d := by
  let x : U := ⟨z, hz⟩
  let : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
  let : Algebra k (U.toScheme.presheaf.stalk x) := algebraStalkOfField k (U.ι ≫ f) x
  have : Nonempty U := ⟨x⟩
  have : IrreducibleSpace U := U.ι.isOpenEmbedding.irreducibleSpace
  have hU : topologicalKrullDim U = d :=
    (topologicalKrullDim_eq_of_isOpen k Z f U U.isOpen ⟨z, hz⟩).symm.trans hd
  obtain ⟨h₁, h₂⟩ := free_and_finrank_kaehlerDifferential_stalk_of_smooth k (U.ι ≫ f) hU x
  have h : fieldToStalk f z ≫ U.ι.stalkMap x = fieldToStalk (U.ι ≫ f) x := by
    simp only [fieldToStalk, Category.assoc, Scheme.Hom.comp_appTop]
    exact congrArg (_ ≫ f.appTop ≫ ·) (Scheme.Hom.germ_stalkMap U.ι ⊤ x trivial)
  have h' : fieldToStalk (U.ι ≫ f) x ≫ (U.stalkIso x).hom = fieldToStalk f z := by
    rw [← h, ← U.stalkIso_inv x, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let e : U.toScheme.presheaf.stalk x ≃ₐ[k] Z.presheaf.stalk z :=
    AlgEquiv.ofRingEquiv (f := (U.stalkIso x).commRingCatIsoToRingEquiv) fun r ↦
      congrArg (fun φ ↦ φ.hom r) h'
  have : Nontrivial (U.toScheme.presheaf.stalk x) := e.toEquiv.nontrivial
  exact h₂ ▸ free_and_finrank_kaehlerDifferential_of_algEquiv e

/-- The local rings of a scheme locally of finite type over a field are essentially of finite type.
-/
theorem essFiniteType_stalk [LocallyOfFiniteType f] (z : Z) :
    letI := algebraStalkOfField k f z
    Algebra.EssFiniteType k (Z.presheaf.stalk z) := by
  let := algebraStalkOfField k f z
  let p : PrimeSpectrum k := f z
  let R := (Spec (.of k)).presheaf.stalk (f z)
  let : Algebra k R := StructureSheaf.stalkAlgebra k p
  let : Algebra R (Z.presheaf.stalk z) := (f.stalkMap z).hom.toAlgebra
  have : IsScalarTower k R (Z.presheaf.stalk z) := isScalarTower_stalkMap k f z
  have : IsLocalization.AtPrime R p.asIdeal := StructureSheaf.IsLocalization.to_stalk k p
  have : Algebra.EssFiniteType k R := .of_isLocalization R p.asIdeal.primeCompl
  have : Algebra.EssFiniteType R (Z.presheaf.stalk z) := LocallyOfFiniteType.stalkMap f z
  exact .comp k R _

/-- **Notation 4.1** (`not:differentials`), the dimensions: for an integral scheme `Z` locally of
finite type over a perfect field `k`, of dimension `d`, the vector space `Ω_{k(Z)/k}` has dimension
`d`, and `Ω^d_{k(Z)/k}` has dimension one. -/
@[paper Lan26n "not:differentials" "the dimensions"]
theorem finrank_kaehlerDifferential_functionField [PerfectField k] [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Module.Finite Z.functionField Ω[Z.functionField⁄k] ∧
      Module.finrank Z.functionField Ω[Z.functionField⁄k] = d ∧
      Module.finrank Z.functionField (⋀[Z.functionField]^d Ω[Z.functionField⁄k]) = 1 := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  have : Algebra.EssFiniteType k Z.functionField := essFiniteType_stalk k f (genericPoint Z)
  have h := KaehlerDifferential.finrank_eq_trdeg k Z.functionField
  have h' := KaehlerDifferential.finrank_exteriorPower_trdeg_eq_one k Z.functionField
  rw [trdeg_functionField_eq k f hd, Cardinal.toNat_natCast] at h h'
  exact ⟨inferInstance, h, h'⟩

end Field

/-- **Lemma 4.3** (`lem:regular-forms`).

Source statement: "Let $k$ be an algebraically closed field, $Z$ a variety over $k$ of Krull
dimension $d$, and $z$ a regular point of $Z$. Then the $\mathcal{O}_{Z,z}$-module
$\Omega^d_{\mathcal{O}_{Z,z}/k}$ is free of rank one, and the inclusion of $\mathcal{O}_{Z,z}$ into
$k(Z)$ induces an injective map from $\Omega^d_{\mathcal{O}_{Z,z}/k}$ to $\Omega^d_{k(Z)/k}$. Its
image depends only on the subring $\mathcal{O}_{Z,z}$ of $k(Z)$."

Here `k` is perfect, and `Z` is an integral scheme locally of finite type over `k`.  The last
conjunct says that every `k`-algebra `A` with the same image in `k(Z)` as `𝒪_{Z,z}` has the same
forms. -/
@[paper Lan26n "lem:regular-forms"]
theorem free_exteriorPower_and_injective_of_isRegularLocalRing_stalk
    (k : Type u) [Field k] [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z)
    [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI := algebraStalkOfField k f z
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    haveI := isScalarTower_algebraStalkOfField k f z
    Module.Free (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) ∧
      Module.finrank (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) = 1 ∧
      Function.Injective
        (KaehlerDifferential.mapExteriorPower k (Z.presheaf.stalk z) Z.functionField d) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra A Z.functionField]
        [IsScalarTower k A Z.functionField],
        Set.range (algebraMap A Z.functionField) =
          Set.range (algebraMap (Z.presheaf.stalk z) Z.functionField) →
        (KaehlerDifferential.integralForms k A Z.functionField d :
            Set (⋀[Z.functionField]^d Ω[Z.functionField⁄k])) =
          KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d := by
  let := algebraStalkOfField k f z
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  have := isScalarTower_algebraStalkOfField k f z
  have h : z ∈ {x : Z | InfinitesimalLifting.SmoothAt f x} :=
    smoothAt_locus_eq_regular_locus k f ▸ ‹IsRegularLocalRing (Z.presheaf.stalk z)›
  obtain ⟨U, hzU, hU⟩ := h
  have : Smooth (U.ι ≫ f) := by
    rw [← f.resLE_comp_ι (U := ⊤) (V := U) le_top]
    infer_instance
  have := essFiniteType_stalk k f z
  obtain ⟨_, h₁⟩ := free_and_finrank_kaehlerDifferential_stalk_of_smooth_restrict k f hd z hzU
  have h₁ : Module.finrank (Z.presheaf.stalk z)
      (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, h₁, Nat.choose_self]
  exact ⟨inferInstance, h₁, KaehlerDifferential.injective_mapExteriorPower k _ _ d,
    fun A _ _ _ _ hA ↦ KaehlerDifferential.integralForms_congr k _ d hA⟩

end AlgebraicGeometry.Scheme
