/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/KoszulLiftSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Koszul.PowerLift.KoszulPowerLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStep
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KInjectiveProducts
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerBridge
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Morphisms from the structure sheaf that factor through a Koszul complex

Let `R` be a commutative ring, `f₁, …, f_r ∈ R`, and `F` the object of `D(𝒪_{Spec R})` of an object
`E` of `D(R)`. If the cohomology modules of `E` in the degrees `-r + 1, …, 0` are `f_i`-power
torsion for all `i`, then every morphism `𝒪_{Spec R} ⟶ F` factors through the Koszul complex of
`f₁^{e+1}, …, f_r^{e+1}` for some `e`.

## Main definitions

* `DCAG.AffineTilde.koszulPowerTildeComplex`: the complex of `𝒪_{Spec R}`-modules of the Koszul
  complex of `f₁^{e+1}, …, f_r^{e+1}`, in the cohomological degrees `-r, …, 0`.
* `DCAG.AffineTilde.koszulPowerUnitTilde`: the map from the structure sheaf to it.
* `DCAG.AffineTilde.derivedTildeFullyFaithfulAnyModel`,
  `DCAG.AffineTilde.mapDerivedCategoryTildeFullyFaithful`: the functor `M ↦ M̃` from `D(R)` to
  `D_QCoh(𝒪_{Spec R})` and to `D(𝒪_{Spec R})` is fully faithful, for all models of the derived
  categories.

## Main results

* `DCAG.AffineTilde.exists_koszulPowerTilde_lift`: the factorization.
* `DCAG.AffineTilde.exists_isAdmissible_koszulPowerTilde_lift`: the same, with the Koszul complex as
  a perfect object supported on `V(f₁, …, f_r)`.

## References

* [Stacks, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks, Tag 0BKC](https://stacks.math.columbia.edu/tag/0BKC)
-/

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.AffineTilde

universe w w' u

variable {R : CommRingCat.{u}} {r : ℕ}

/-! ### The sheafified Koszul power complex and its canonical map -/

/-- The complex of `𝒪_{Spec R}`-modules of the Koszul complex of `f₁^{e+1}, …, f_r^{e+1}`, in the
cohomological degrees `-r, …, 0`. -/
abbrev koszulPowerTildeComplex (f : Fin r → R) (e : ℕ) : CochainComplex (Spec R).Modules ℤ :=
  tildeComplex ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)).obj
    (Koszul.seqComplex fun i ↦ f i ^ (e + 1)))

section StructureSheaf

variable (R)

/-- The structure sheaf of `Spec R` as a complex in degree zero. -/
abbrev structureSheafSingleComplex : CochainComplex (Spec R).Modules ℤ :=
  ((CochainComplex.singleFunctors (Spec R).Modules).functor 0).obj
    (show (Spec R).Modules from SheafOfModules.unit (Spec R).ringCatSheaf)

/-- The complex of `𝒪_{Spec R}`-modules of `R` in degree zero is the structure sheaf in degree zero.
-/
def tildeSingleSelfIso :
    tildeComplex (((CochainComplex.singleFunctors (ModuleCat.{u} R)).functor 0).obj
        (ModuleCat.of R R)) ≅ structureSheafSingleComplex R :=
  ((tilde.functor R).mapCochainComplexSingleFunctor 0).app (ModuleCat.of R R) ≪≫
    ((CochainComplex.singleFunctors (Spec R).Modules).functor 0).mapIso tildeSelf

end StructureSheaf

/-- The map from the structure sheaf in degree zero to the Koszul complex of
`f₁^{e+1}, …, f_r^{e+1}`, induced by the map `R[0] ⟶ K(f₁^{e+1}, …, f_r^{e+1})` of complexes of
modules, `AdicKoszul.koszulPowerUnit`. -/
def koszulPowerUnitTilde (f : Fin r → R) (e : ℕ) :
    structureSheafSingleComplex R ⟶ koszulPowerTildeComplex f e :=
  (tildeSingleSelfIso R).inv ≫
    ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (AdicKoszul.koszulPowerUnit f e)

/-! ### Full faithfulness of derived sheafification at an arbitrary model -/

/-- The functor `M ↦ M̃` from `D(R)` to `D_QCoh(𝒪_{Spec R})` is fully faithful, for all models of
the two derived categories. -/
def derivedTildeFullyFaithfulAnyModel (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    (derivedTilde R).FullyFaithful :=
  have : ∀ M : DerivedCategory (ModuleCat.{u} R),
      IsIso ((derivedTildeGlobalSectionsAdjunction R).val.unit.app M) := fun M ↦
    isIso_derivedTildeGlobalSectionsAdjunction_unit_app_of_quasiIso R
      (fun M' _ s hI hs ↦ quasiIso_globalSectionsOver_map_tilde R M' s hI hs) M
  have : IsIso (derivedTildeGlobalSectionsAdjunction R).val.unit :=
    NatIso.isIso_of_isIso_app _
  Functor.FullyFaithful.ofCompFaithful
    (G := (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι)
    (derivedTildeGlobalSectionsAdjunction R).val.fullyFaithfulLOfIsIsoUnit

/-- The functor `M ↦ M̃` from `D(R)` to `D(𝒪_{Spec R})` is fully faithful, for all models of the two
derived categories. -/
def mapDerivedCategoryTildeFullyFaithful (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    ((tilde.functor R).mapDerivedCategory
      (C₁ := ModuleCat.{u} R) (C₂ := (Spec R).Modules)).FullyFaithful :=
  ((derivedTildeFullyFaithfulAnyModel.{w, w'} R).comp
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).fullyFaithfulι).ofIso
    (derivedTildeCompι R)

/-! ### The lift -/

/-- The statement of `exists_koszulPowerTilde_lift` for the sheaf of `R` in place of the structure
sheaf. -/
private theorem exists_koszulPowerTilde_lift_tildeComplex
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules]
    (f : Fin r → R) {F : DerivedCategory (Spec R).Modules}
    (E : DerivedCategory (ModuleCat.{u} R))
    (hEF : (tilde.functor R).mapDerivedCategory.obj E ≅ F)
    (hE : ∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
      ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj E,
        ∃ k : ℕ, f i ^ k • x = 0)
    (s : DerivedCategory.Q.obj (tildeComplex
      (((CochainComplex.singleFunctors (ModuleCat.{u} R)).functor 0).obj
        (ModuleCat.of R R))) ⟶ F) :
    ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ F,
      s = DerivedCategory.Q.map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (AdicKoszul.koszulPowerUnit f e)) ≫ t := by
  let hff := mapDerivedCategoryTildeFullyFaithful.{w, w'} R
  obtain ⟨e, t₀, ht₀⟩ := DCAG.Koszul.PowerLift.exists_koszulPower_lift_koszulCochain f E hE
    (hff.preimage ((tilde.functor R).mapDerivedCategoryFactors.hom.app _ ≫ s ≫ hEF.inv))
  refine ⟨e, (tilde.functor R).mapDerivedCategoryFactors.inv.app _ ≫
    (tilde.functor R).mapDerivedCategory.map t₀ ≫ hEF.hom, ?_⟩
  have hnat := (tilde.functor R).mapDerivedCategoryFactors.inv.naturality
    (AdicKoszul.koszulPowerUnit f e)
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, ← Functor.map_comp_assoc, ← ht₀, hff.map_preimage]
  simp

/-- Let `f₁, …, f_r ∈ R` and let `F` be the object of `D(𝒪_{Spec R})` of an object `E` of `D(R)`. If
for all `i` and all `n` with `-r + 1 ≤ n ≤ 0` every element of `Hⁿ(E)` is annihilated by a power of
`f_i`, then every morphism `𝒪_{Spec R} ⟶ F` factors through `koszulPowerUnitTilde f e` for some `e`.
-/
theorem exists_koszulPowerTilde_lift
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules]
    (f : Fin r → R)
    {F : DerivedCategory (Spec R).Modules} (E : DerivedCategory (ModuleCat.{u} R))
    (hEF : (tilde.functor R).mapDerivedCategory.obj E ≅ F)
    (hE : ∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
      ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj E,
        ∃ k : ℕ, f i ^ k • x = 0)
    (s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ F) :
    ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ F,
      s = DerivedCategory.Q.map (koszulPowerUnitTilde f e) ≫ t := by
  obtain ⟨e, t, ht⟩ := exists_koszulPowerTilde_lift_tildeComplex f E hEF hE
    (DerivedCategory.Q.map (tildeSingleSelfIso R).hom ≫ s)
  refine ⟨e, t, ?_⟩
  rw [koszulPowerUnitTilde, Functor.map_comp, Category.assoc, ← ht, ← Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-! ### The lift by an admissible object, at the standard model -/

/-- The elements `f₁^{e+1}, …, f_r^{e+1}` have the same zero locus as `f₁, …, f_r`. -/
theorem zeroLocus_range_pow (f : Fin r → R) (e : ℕ) :
    PrimeSpectrum.zeroLocus (Set.range fun i ↦ f i ^ (e + 1)) =
      PrimeSpectrum.zeroLocus (Set.range f) := by
  ext x
  simp only [PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, SetLike.mem_coe]
  exact forall_congr' fun i ↦ x.isPrime.pow_mem_iff_mem (e + 1) e.succ_pos

/-- Let `f₁, …, f_r`, `E` and `F` be as in `exists_koszulPowerTilde_lift`. Then every morphism
`𝒪_{Spec R} ⟶ F` factors, for some `e`, through the Koszul complex of `f₁^{e+1}, …, f_r^{e+1}`,
which is perfect with cohomology supported on `V(f₁, …, f_r)`. -/
theorem exists_isAdmissible_koszulPowerTilde_lift [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (f : Fin r → R) :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ {F : DerivedCategory (Spec R).Modules} (E : DerivedCategory (ModuleCat.{u} R)),
      ((tilde.functor R).mapDerivedCategory.obj E ≅ F) →
      (∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
        ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj E,
          ∃ k : ℕ, f i ^ k • x = 0) →
      ∀ s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ F,
      ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ F,
        PerfectApproximation.IsAdmissible (Spec R) (PrimeSpectrum.zeroLocus (Set.range f))
            (DerivedCategory.Q.obj (koszulPowerTildeComplex f e)) ∧
          s = DerivedCategory.Q.map (koszulPowerUnitTilde f e) ≫ t := by
  intro _inst F E hEF hE s
  obtain ⟨e, t, ht⟩ := exists_koszulPowerTilde_lift f E hEF hE s
  refine ⟨e, t, ?_, ht⟩
  rw [← zeroLocus_range_pow f e]
  exact isAdmissible_Q_obj_tildeComplex_extend_seqComplex _

end DCAG.AffineTilde
