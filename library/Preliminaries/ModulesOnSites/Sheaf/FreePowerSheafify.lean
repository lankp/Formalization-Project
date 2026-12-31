/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerSheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.SymmetricPower.MonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk

/-!
# Symmetric and exterior powers of a finite free sheaf of modules

Let `ι` be a finite type and `O` a sheaf of commutative rings on a site.

## Main definitions

* `DCAG.SheafOfModules.symPowFreeIso`: the presheaf of `n`-th symmetric powers of the free sheaf of
  modules on `ι` is free on the monomials of degree `n`.
* `DCAG.SheafOfModules.extPowFreeIso`: the presheaf of `n`-th exterior powers is free on the subsets
  with `n` elements.
* `DCAG.SheafOfModules.exteriorPowerFreeIso`: the `n`-th exterior power of the free sheaf of modules
  on `ι` is free on the subsets with `n` elements.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.GradedAlgebra (ringSheafOfIsSheaf)

universe w'

namespace Finsupp

/-- The degree-`n` multidegrees in finitely many variables form a finite type. -/
instance instFiniteDegreeEq {κ : Type*} [Finite κ] (n : ℕ) :
    Finite {d : κ →₀ ℕ | d.degree = n} :=
  (Finsupp.finite_of_degree_eq n).to_subtype

/-- A multidegree of total degree `n` can be enumerated by `Fin n`, independently of what is being
multiplied. -/
theorem exists_prod_fin_eq_prod {κ : Type*} (n : ℕ) (d : {d : κ →₀ ℕ | d.degree = n}) :
    ∃ σ : Fin n → κ, ∀ {A : Type w'} [CommMonoid A] (v : κ → A),
      ∏ i : Fin n, v (σ i) = (d : κ →₀ ℕ).prod fun i e => v i ^ e := by
  have hlen : (d : κ →₀ ℕ).toMultiset.toList.length = n := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact d.2
  refine ⟨fun i => (d : κ →₀ ℕ).toMultiset.toList[(i.cast hlen.symm :
    Fin (d : κ →₀ ℕ).toMultiset.toList.length).1], ?_⟩
  intro A _ v
  rw [Fin.prod_congr' (fun i : Fin (d : κ →₀ ℕ).toMultiset.toList.length =>
      v (d : κ →₀ ℕ).toMultiset.toList[i.1]) hlen.symm, ← Fin.prod_ofFn,
    List.ofFn_getElem_eq_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.prod_map_toMultiset]

end Finsupp

namespace SymPow

/-- The monomial formula for the basis of a symmetric power, with the enumeration of the multidegree
chosen before the module. -/
theorem exists_prod_ι_eq_coe_basisSymmetricPower_uniform {κ : Type*} (n : ℕ)
    (d : {d : κ →₀ ℕ | d.degree = n}) :
    ∃ σ : Fin n → κ, ∀ {R : Type w'} [CommRing R] {M : Type w'} [AddCommGroup M] [Module R M]
      (b : Module.Basis κ R M), ∏ i : Fin n, SymmetricAlgebra.ι R M (b (σ i)) =
        ((basisSymmetricPower b n d : symmetricPower n R M) : SymmetricAlgebra R M) := by
  obtain ⟨σ, hσ⟩ := Finsupp.exists_prod_fin_eq_prod n d
  refine ⟨σ, ?_⟩
  intro R _ M _ _ b
  exact (hσ fun k => SymmetricAlgebra.ι R M (b k)).trans (coe_basisSymmetricPower_apply ..).symm

end SymPow

universe v u₁ u

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{u}}
  (hO : Presheaf.IsSheaf J (O ⋙ forget₂ CommRingCat RingCat))
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The coordinates of the `i`-th vector of `DCAG.SheafOfModules.freeCoordBasis` are the
Kronecker delta at `i`. -/
theorem freeCoord_freeCoordBasis {ι : Type u} [DecidableEq ι] [Finite ι] (V : Cᵒᵖ) (i : ι) :
    freeCoord (S := ringSheafOfIsSheaf hO) V (freeCoordBasis hO V i) = Pi.single i 1 := by
  rw [freeCoordBasis, Module.Basis.map_apply, ← freeCoordLinearEquiv_apply hO V,
    LinearEquiv.apply_symm_apply, Pi.basisFun_apply]

/-- The basis of the sections of a finite free sheaf of modules is natural. The restriction map
carries the `i`-th basis vector over `V` to the `i`-th basis vector over `W`. -/
theorem freeCoordBasis_map {ι : Type u} [DecidableEq ι] [Finite ι] {V W : Cᵒᵖ} (m : V ⟶ W)
    (i : ι) :
    (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.map m
        (freeCoordBasis hO V i) = freeCoordBasis hO W i := by
  refine (freeCoord_bijective (S := ringSheafOfIsSheaf hO) W).1 ?_
  rw [freeCoord_freeCoordBasis hO W i]
  funext j
  rw [freeCoord_map, freeCoord_freeCoordBasis hO V i]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- The monomial basis of the sectionwise symmetric power of a finite free sheaf of modules is
natural. -/
theorem basisSymPowSections_map {ι : Type u} [DecidableEq ι] [Finite ι] (n : ℕ) {V W : Cᵒᵖ}
    (m : V ⟶ W) (d : {d : ι →₀ ℕ | d.degree = n}) :
    (PresheafOfModules.symPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).map m
      (basisSymPowSections hO n V d) = basisSymPowSections hO n W d := by
  obtain ⟨σ, hσ⟩ := SymPow.exists_prod_ι_eq_coe_basisSymmetricPower_uniform n d
  have hb : ∀ X : Cᵒᵖ, (↑(PresheafOfModules.symPowSections n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val X
          (basisSymPowSections hO n X d)) :
      SymmetricAlgebra (ToType ((ringSheafOfIsSheaf hO).obj.obj X))
        (ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj X))) =
      ∏ i : Fin n, SymmetricAlgebra.ι _ _ (freeCoordBasis hO X (σ i)) := by
    intro X
    rw [basisSymPowSections, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, ← hσ]
  refine (PresheafOfModules.symPowSections n _ W).injective (Subtype.ext ?_)
  rw [PresheafOfModules.symPowSections_map_prod_ι n _ m (fun i => freeCoordBasis hO V (σ i)) _
    (hb V), hb W]
  exact Finset.prod_congr rfl fun i _ => by rw [freeCoordBasis_map]

/-- The basis of the sectionwise exterior power of a finite free sheaf of modules is natural. The
exterior analogue of `DCAG.SheafOfModules.basisSymPowSections_map`. -/
theorem basisExtPowSections_map {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ) {V W : Cᵒᵖ}
    (m : V ⟶ W) (s : Set.powersetCard ι n) :
    (PresheafOfModules.extPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).map m
      (basisExtPowSections hO n V s) = basisExtPowSections hO n W s := by
  have hb : ∀ X : Cᵒᵖ, (↑(PresheafOfModules.extPowSections n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val X
          (basisExtPowSections hO n X s)) :
      ExteriorAlgebra (ToType ((ringSheafOfIsSheaf hO).obj.obj X))
        (ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj X))) =
      ExteriorAlgebra.ιMulti _ n
        fun i => freeCoordBasis hO X (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
    intro X
    rw [basisExtPowSections, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact (exteriorPower.ιMulti_apply_coe ..)
  refine (PresheafOfModules.extPowSections n _ W).injective (Subtype.ext ?_)
  rw [PresheafOfModules.extPowSections_map, hb V, ExteriorAlgebra.mapₛₗ_ιMulti, hb W]
  exact congrArg (fun g : Fin n → ToType ((_root_.SheafOfModules.free
      (R := ringSheafOfIsSheaf hO) ι).val.obj W) => ExteriorAlgebra.ιMulti _ n g)
    (funext fun i => by rw [PresheafOfModules.restrictₛₗ_apply, freeCoordBasis_map])

/-! ### The presheaf-level isomorphisms -/

/-- The symmetric power of the sections of a finite free sheaf of modules over an object is the
module of sections of the free sheaf of modules on the monomials of degree `n`. -/
noncomputable def symPowFreeEquiv {ι : Type u} [DecidableEq ι] [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    ToType ((PresheafOfModules.symPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V) ≃ₗ[
      ToType ((ringSheafOfIsSheaf hO).obj.obj V)]
      ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO)
        {d : ι →₀ ℕ | d.degree = n}).val.obj V) :=
  (basisSymPowSections hO n V).equiv (freeCoordBasis hO V) (Equiv.refl _)

/-- The presheaf of sectionwise symmetric powers of a finite free sheaf of modules is the free
presheaf of modules on the degree-`n` multidegrees. -/
noncomputable def symPowFreeIso {ι : Type u} [DecidableEq ι] [Finite ι] (n : ℕ) :
    PresheafOfModules.symPow n (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val ≅
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO)
        {d : ι →₀ ℕ | d.degree = n}).val :=
  PresheafOfModules.isoMk (fun V => (symPowFreeEquiv hO n V).toModuleIso) fun {V W} m =>
    ModuleCat.hom_ext ((basisSymPowSections hO n V).ext fun d => by
      change symPowFreeEquiv hO n W ((PresheafOfModules.symPow n
          (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).map m
            (basisSymPowSections hO n V d)) =
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO)
          {d : ι →₀ ℕ | d.degree = n}).val.map m
            (symPowFreeEquiv hO n V (basisSymPowSections hO n V d))
      rw [basisSymPowSections_map, symPowFreeEquiv, symPowFreeEquiv, Module.Basis.equiv_apply,
        Module.Basis.equiv_apply, freeCoordBasis_map])

/-- The exterior power of the sections of a finite free sheaf of modules over an object is the
module of sections of the free sheaf of modules on the subsets with `n` elements. -/
noncomputable def extPowFreeEquiv {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    ToType ((PresheafOfModules.extPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V) ≃ₗ[
      ToType ((ringSheafOfIsSheaf hO).obj.obj V)]
      ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO)
        (Set.powersetCard ι n)).val.obj V) :=
  (basisExtPowSections hO n V).equiv (freeCoordBasis hO V) (Equiv.refl _)

/-- The presheaf of sectionwise exterior powers of a finite free sheaf of modules is the free
presheaf of modules on the `n`-element subsets of the index type. -/
noncomputable def extPowFreeIso {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ) :
    PresheafOfModules.extPow n (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val ≅
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) (Set.powersetCard ι n)).val :=
  PresheafOfModules.isoMk (fun V => (extPowFreeEquiv hO n V).toModuleIso) fun {V W} m =>
    ModuleCat.hom_ext ((basisExtPowSections hO n V).ext fun s => by
      change extPowFreeEquiv hO n W ((PresheafOfModules.extPow n
          (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).map m
            (basisExtPowSections hO n V s)) =
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO)
          (Set.powersetCard ι n)).val.map m
            (extPowFreeEquiv hO n V (basisExtPowSections hO n V s))
      rw [basisExtPowSections_map, extPowFreeEquiv, extPowFreeEquiv, Module.Basis.equiv_apply,
        Module.Basis.equiv_apply, freeCoordBasis_map])

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules

/-! ### The sheaf-level statement -/

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {Osharp : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The degree-`n` exterior power of a finite free sheaf of modules is free on the `n`-element
subsets of the index type. -/
noncomputable def exteriorPowerFreeIso {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J
      (_root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) ι)) :
    A.exteriorPower n ≅ _root_.SheafOfModules.free
      (R := CategoryTheory.Sheaf.toRingCat J Osharp) (Set.powersetCard ι n) :=
  (_root_.SheafOfModules.exteriorPowerSheafifyIso J A n).trans
    (((PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).mapIso
        (extPowFreeIso (CategoryTheory.Sheaf.toRingCat J Osharp).property n)).trans
      (_root_.SheafOfModules.sheafifyValIso J _))

variable {F : _root_.SheafOfModules.{u} (CategoryTheory.Sheaf.toRingCat J Osharp)}

/-- `DCAG.SheafOfModules.exteriorPowerFreeIso` for a sheaf of modules merely *isomorphic* to a
finite free one. -/
noncomputable def exteriorPowerFreeIsoOfIso {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F)
    (e : F ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) ι) :
    A.exteriorPower n ≅ _root_.SheafOfModules.free
      (R := CategoryTheory.Sheaf.toRingCat J Osharp) (Set.powersetCard ι n) :=
  exteriorPowerFreeIso J n (_root_.SheafOfModules.TensorExteriorSymmetricAlgebras.ofIso J e A)

/-- Every exterior power of a sheaf of modules isomorphic to a finite free one is free of finite
rank. -/
theorem exists_finite_nonempty_iso_free_exteriorPower (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F) (ι : Type u) [Finite ι]
    (e : F ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) ι) :
    ∃ K : Type u, Finite K ∧ Nonempty (A.exteriorPower n ≅
      _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) K) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨Set.powersetCard ι n, inferInstance, ⟨exteriorPowerFreeIsoOfIso J n A e⟩⟩

end DCAG.SheafOfModules

end
