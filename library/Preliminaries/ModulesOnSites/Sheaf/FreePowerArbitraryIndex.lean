/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerArbitraryIndex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk

/-!
# Exterior powers of free sheaves of modules on an arbitrary index type

## Main definitions

* `DCAG.SheafOfModules.exteriorPowerFreeIsoAnyIndex`: the `n`-th exterior power of the free sheaf of
  modules on `γ` is the free sheaf of modules on the subsets of `γ` with `n` elements.
* `DCAG.PresheafOfModules.freeConst`: the free presheaf of modules on a type.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u₁ u

namespace DCAG.PresheafOfModules

variable {C : Type u₁} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- The free presheaf of modules on a constant presheaf of types. -/
noncomputable abbrev freeConst (γ : Type u) : PresheafOfModules.{u} R :=
  PresheafOfModules.freeObj ((Functor.const Cᵒᵖ).obj γ)

/-- The standard basis of the sections of `freeConst γ`. -/
noncomputable def freeConstBasis (γ : Type u) (V : Cᵒᵖ) :
    Module.Basis γ (ToType (R.obj V)) (ToType ((freeConst (R := R) γ).obj V)) :=
  Finsupp.basisSingleOne

/-- The restriction maps of `freeConst γ` send each standard basis vector to the standard basis
vector of the same index. -/
theorem freeConstBasis_map (γ : Type u) {V W : Cᵒᵖ} (m : V ⟶ W) (i : γ) :
    (freeConst (R := R) γ).map m (freeConstBasis γ V i) = freeConstBasis γ W i :=
  ModuleCat.freeDesc_apply _ i

/-- A morphism out of `freeConst γ` is determined by its values on the standard basis. -/
theorem freeConst_hom_ext {γ : Type u} {M : PresheafOfModules.{u} R}
    {f g : freeConst (R := R) γ ⟶ M}
    (h : ∀ (V : Cᵒᵖ) (i : γ), f.app V (freeConstBasis γ V i) = g.app V (freeConstBasis γ V i)) :
    f = g :=
  PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext ((freeConstBasis γ V).ext (h V))

/-- The morphism out of `freeConst γ` sending the `i`-th basis vector to the global section
`s i`. -/
noncomputable def freeConstDesc {γ : Type u} {M : PresheafOfModules.{u} R}
    (s : γ → M.sections) : freeConst (R := R) γ ⟶ M :=
  PresheafOfModules.freeObjDesc
    { app := fun V => ↾fun i => (s i).val V
      naturality := fun {_ _} m => by ext i; exact ((s i).2 m).symm }

/-- `freeConstDesc s` sends the `i`-th standard basis vector over `V` to the value of `s i` at
`V`. -/
@[simp]
theorem freeConstDesc_app_basis {γ : Type u} {M : PresheafOfModules.{u} R} (s : γ → M.sections)
    (V : Cᵒᵖ) (i : γ) :
    (freeConstDesc s).app V (freeConstBasis γ V i) = (s i).val V :=
  ModuleCat.freeDesc_apply (↾fun i => (s i).val V) i

/-- The tautological global section of `freeConst γ` indexed by `i`. -/
noncomputable def freeConstSection {γ : Type u} (i : γ) : (freeConst (R := R) γ).sections :=
  PresheafOfModules.sectionsMk (fun V => freeConstBasis γ V i)
    fun {_ _} m => freeConstBasis_map γ m i

/-- On global sections, `freeConstDesc s` sends `freeConstSection i` to `s i`. -/
theorem sectionsMap_freeConstDesc {γ : Type u} {M : PresheafOfModules.{u} R}
    (s : γ → M.sections) (i : γ) :
    PresheafOfModules.sectionsMap (freeConstDesc s) (freeConstSection i) = s i :=
  PresheafOfModules.sections_ext _ _ fun V => freeConstDesc_app_basis s V i

/-- The composite of `freeConstDesc s` with `ψ` is `freeConstDesc` of the images of the global
sections `s i` under `ψ`. -/
theorem freeConstDesc_comp {γ : Type u} {M N : PresheafOfModules.{u} R} (s : γ → M.sections)
    (ψ : M ⟶ N) :
    freeConstDesc s ≫ ψ = freeConstDesc fun i => PresheafOfModules.sectionsMap ψ (s i) :=
  freeConst_hom_ext fun V i =>
    Eq.trans (congrArg (fun x : M.obj V => ψ.app V x) (freeConstDesc_app_basis s V i))
      (freeConstDesc_app_basis (fun i => PresheafOfModules.sectionsMap ψ (s i)) V i).symm

/-- The morphism out of `freeConst γ` prescribed by the tautological global sections is the
identity. -/
theorem freeConstDesc_freeConstSection (γ : Type u) :
    freeConstDesc (fun i : γ => freeConstSection (R := R) i) = 𝟙 (freeConst (R := R) γ) :=
  freeConst_hom_ext fun V i => freeConstDesc_app_basis _ V i

/-- The global section corresponding to `f ≫ ψ` under `unitHomEquiv` is the image under `ψ` of the
global section corresponding to `f`. -/
theorem sectionsMap_unitHomEquiv {M N : PresheafOfModules.{u} R}
    (f : PresheafOfModules.unit R ⟶ M) (ψ : M ⟶ N) :
    PresheafOfModules.sectionsMap ψ (PresheafOfModules.unitHomEquiv M f) =
      PresheafOfModules.unitHomEquiv N (f ≫ ψ) := rfl

/-! ### `freeConst γ` is a coproduct of copies of the unit -/

section Coproduct

variable (γ : Type u) [HasCoproduct fun _ : γ => PresheafOfModules.unit R]

/-- The free presheaf of modules on a type is the coproduct of copies of the unit indexed by that
type. -/
noncomputable def freeConstCoprodIso :
    freeConst (R := R) γ ≅ ∐ fun _ : γ => PresheafOfModules.unit R where
  hom := freeConstDesc fun i => PresheafOfModules.unitHomEquiv _
    (Sigma.ι (fun _ : γ => PresheafOfModules.unit R) i)
  inv := Sigma.desc fun i =>
    (PresheafOfModules.unitHomEquiv (freeConst (R := R) γ)).symm (freeConstSection i)
  hom_inv_id := by
    rw [freeConstDesc_comp]
    refine Eq.trans (congrArg freeConstDesc (funext fun i => ?_))
      (freeConstDesc_freeConstSection γ)
    rw [sectionsMap_unitHomEquiv, Sigma.ι_comp_desc]
    exact (PresheafOfModules.unitHomEquiv (freeConst (R := R) γ)).apply_symm_apply _
  inv_hom_id := Sigma.hom_ext _ _ fun i => by
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
    refine (PresheafOfModules.unitHomEquiv _).injective ?_
    rw [← sectionsMap_unitHomEquiv,
      (PresheafOfModules.unitHomEquiv (freeConst (R := R) γ)).apply_symm_apply]
    exact sectionsMap_freeConstDesc _ i

end Coproduct

/-! ### The symmetric powers -/

variable {O : Cᵒᵖ ⥤ CommRingCat.{u}}

/-! ### The exterior powers -/

/-- A basis of the sections of `extPow n (freeConst γ)`. -/
noncomputable def basisExtPowFreeConst (γ : Type u) [LinearOrder γ] (n : ℕ) (V : Cᵒᵖ) :
    Module.Basis ↥(Set.powersetCard γ n)
      (ToType ((O ⋙ forget₂ _ RingCat).obj V))
      (ToType ((PresheafOfModules.extPow n (freeConst (R := O ⋙ forget₂ _ RingCat) γ)).obj V)) :=
  ((freeConstBasis γ V).exteriorPower n).map
    (PresheafOfModules.extPowSections n (freeConst (R := O ⋙ forget₂ _ RingCat) γ) V).symm

/-- The restriction maps of `extPow n (freeConst γ)` send each basis vector to the basis vector of
the same `n`-element subset. -/
theorem basisExtPowFreeConst_map (γ : Type u) [LinearOrder γ] (n : ℕ) {V W : Cᵒᵖ} (m : V ⟶ W)
    (s : Set.powersetCard γ n) :
    (PresheafOfModules.extPow n (freeConst (R := O ⋙ forget₂ _ RingCat) γ)).map m
      (basisExtPowFreeConst γ n V s) = basisExtPowFreeConst γ n W s := by
  have hb : ∀ X : Cᵒᵖ, (↑(PresheafOfModules.extPowSections n
        (freeConst (R := O ⋙ forget₂ _ RingCat) γ) X (basisExtPowFreeConst γ n X s)) :
      ExteriorAlgebra (ToType ((O ⋙ forget₂ _ RingCat).obj X))
        (ToType ((freeConst (R := O ⋙ forget₂ _ RingCat) γ).obj X))) =
      ExteriorAlgebra.ιMulti _ n
        fun i => freeConstBasis γ X (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
    intro X
    rw [basisExtPowFreeConst, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact (exteriorPower.ιMulti_apply_coe ..)
  refine (PresheafOfModules.extPowSections n _ W).injective (Subtype.ext ?_)
  rw [PresheafOfModules.extPowSections_map, hb V, ExteriorAlgebra.mapₛₗ_ιMulti, hb W]
  exact congrArg
    (fun g : Fin n → ToType ((freeConst (R := O ⋙ forget₂ _ RingCat) γ).obj W) =>
      ExteriorAlgebra.ιMulti _ n g)
    (funext fun i => by rw [PresheafOfModules.restrictₛₗ_apply, freeConstBasis_map])

/-- Sections of `extPow n (freeConst γ)` over an object, matched with the sections of
`freeConst (Set.powersetCard γ n)`. -/
noncomputable def extPowFreeConstEquiv (γ : Type u) [LinearOrder γ] (n : ℕ) (V : Cᵒᵖ) :
    ToType ((PresheafOfModules.extPow n (freeConst (R := O ⋙ forget₂ _ RingCat) γ)).obj V) ≃ₗ[
      ToType ((O ⋙ forget₂ _ RingCat).obj V)]
      ToType ((freeConst (R := O ⋙ forget₂ _ RingCat) ↥(Set.powersetCard γ n)).obj V) :=
  (basisExtPowFreeConst γ n V).equiv (freeConstBasis _ V) (Equiv.refl _)

/-- The sectionwise exterior power of a free presheaf of modules is free. -/
noncomputable def extPowFreeConstIso (γ : Type u) [LinearOrder γ] (n : ℕ) :
    PresheafOfModules.extPow n (freeConst (R := O ⋙ forget₂ _ RingCat) γ) ≅
      freeConst (R := O ⋙ forget₂ _ RingCat) ↥(Set.powersetCard γ n) :=
  PresheafOfModules.isoMk (fun V => (extPowFreeConstEquiv γ n V).toModuleIso) fun {V W} m =>
    ModuleCat.hom_ext ((basisExtPowFreeConst γ n V).ext fun s => by
      change extPowFreeConstEquiv γ n W ((PresheafOfModules.extPow n
          (freeConst (R := O ⋙ forget₂ _ RingCat) γ)).map m (basisExtPowFreeConst γ n V s)) =
        (freeConst (R := O ⋙ forget₂ _ RingCat) ↥(Set.powersetCard γ n)).map m
          (extPowFreeConstEquiv γ n V (basisExtPowFreeConst γ n V s))
      rw [basisExtPowFreeConst_map, extPowFreeConstEquiv, extPowFreeConstEquiv,
        Module.Basis.equiv_apply, Module.Basis.equiv_apply, freeConstBasis_map])

end DCAG.PresheafOfModules

namespace DCAG.SheafOfModules

open CategoryTheory.Sheaf DCAG.PresheafOfModules

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {Osharp : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- Sheafifying the unit presheaf of modules gives the unit sheaf of modules. -/
noncomputable def sheafifyUnitPresheafIso :
    (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
        (PresheafOfModules.unit (toRingCat J Osharp).obj) ≅
      _root_.SheafOfModules.unit (toRingCat J Osharp) :=
  _root_.SheafOfModules.sheafifyValIso J (_root_.SheafOfModules.unit (toRingCat J Osharp))

/-- Sheafifying the free presheaf of modules on a type gives the free sheaf of modules on that type,
for an arbitrary index type. -/
noncomputable def sheafifyFreeConstIso (γ : Type u) :
    (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
        (freeConst (R := (toRingCat J Osharp).obj) γ) ≅
      _root_.SheafOfModules.free (R := toRingCat J Osharp) γ :=
  let F := PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)
  have _ : PreservesColimitsOfSize.{u, u} F :=
    (PresheafOfModules.sheafificationAdjunction
      (toRingCatMap J (𝟙 Osharp.obj))).leftAdjoint_preservesColimits
  have _ : HasColimitsOfShape (Discrete γ) (PresheafOfModules.{u} (toRingCat J Osharp).obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  have _ : HasColimitsOfShape (Discrete γ) (_root_.SheafOfModules.{u} (toRingCat J Osharp)) :=
    _root_.SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
      _ _
  (F.mapIso (freeConstCoprodIso γ)).trans
    ((PreservesCoproduct.iso F fun _ : γ => PresheafOfModules.unit (toRingCat J Osharp).obj).trans
      (Sigma.mapIso fun _ : γ => sheafifyUnitPresheafIso J))

/-! ### The symmetric and exterior powers of a free sheaf of modules -/

/-- The degree-`n` exterior power of the free sheaf of modules on `γ` is the sheafification of the
`n`-th exterior power of the free presheaf of modules on `γ`. -/
noncomputable def exteriorPowerSheafifyFreeConstIso (γ : Type u) (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J
      (_root_.SheafOfModules.free (R := toRingCat J Osharp) γ)) :
    A.exteriorPower n ≅ (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
      (PresheafOfModules.extPow n (freeConst (R := (toRingCat J Osharp).obj) γ)) :=
  _root_.SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorAlgebraIso
    (_root_.SheafOfModules.TensorExteriorSymmetricAlgebras.ofIso J
      (sheafifyFreeConstIso J γ).symm A)
    (_root_.SheafOfModules.tensorExteriorSymmetricAlgebras J (𝟙 Osharp.obj)
      (freeConst (R := (toRingCat J Osharp).obj) γ)) (n : ℤ)

/-- The degree-`n` exterior power of a free sheaf of modules on an arbitrary index type is free on
the `n`-element subsets of the index type. -/
noncomputable def exteriorPowerFreeIsoAnyIndex (γ : Type u) [LinearOrder γ] (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J
      (_root_.SheafOfModules.free (R := toRingCat J Osharp) γ)) :
    A.exteriorPower n ≅
      _root_.SheafOfModules.free (R := toRingCat J Osharp) ↥(Set.powersetCard γ n) :=
  (exteriorPowerSheafifyFreeConstIso J γ n A).trans
    (((PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).mapIso
      (extPowFreeConstIso (O := Osharp.obj) γ n)).trans
        (sheafifyFreeConstIso J ↥(Set.powersetCard γ n)))

variable {F : _root_.SheafOfModules.{u} (toRingCat J Osharp)}

/-- `DCAG.SheafOfModules.exteriorPowerFreeIsoAnyIndex` for a sheaf of modules merely
*isomorphic* to a free one. -/
noncomputable def exteriorPowerFreeIsoOfIsoAnyIndex (γ : Type u) [LinearOrder γ] (n : ℕ)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F)
    (e : F ≅ _root_.SheafOfModules.free (R := toRingCat J Osharp) γ) :
    A.exteriorPower n ≅
      _root_.SheafOfModules.free (R := toRingCat J Osharp) ↥(Set.powersetCard γ n) :=
  exteriorPowerFreeIsoAnyIndex J γ n
    (_root_.SheafOfModules.TensorExteriorSymmetricAlgebras.ofIso J e A)

end DCAG.SheafOfModules

end
