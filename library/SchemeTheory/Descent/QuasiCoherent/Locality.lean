/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiDatumAssembly.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiTransitionExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.FpqcRefinementTransport
public import SchemeTheory.Descent.QuasiCoherent.GluedDatum

/-!
# Effectivity of quasi-coherent descent data is local

Let `𝒰` and `𝒲` be fpqc covering families of a scheme `S`.  If quasi-coherent descent data for `𝒲`
and for the base changes of `𝒰` to the members of `𝒲` are effective, then so are those for `𝒰`.

A descent datum for `𝒰` gives a quasi-coherent module on each member of `𝒲`.  These modules form a
descent datum for `𝒲`, whose module on `S` is that of the given datum.

## Main definitions

* `AlgebraicGeometry.QuasicoherentDescentData.gluedDatum`: the descent datum for `𝒲`.

## Main results

* `AlgebraicGeometry.QuasicoherentDescentData.pullHom_ext_of_mem_fpqcPrecoverage`: morphisms between
  pullbacks of quasi-coherent modules are determined on an fpqc covering family.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_of_pullback₁`: effectivity is local.

## References

* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Pseudofunctor
  Pseudofunctor.LocallyDiscreteOpToCat

universe w v u

namespace AlgebraicGeometry

namespace QuasicoherentDescentData

/-! ### Base change of a family -/

/-- The base change of an fpqc covering family is an fpqc covering family. -/
theorem mem_fpqcPrecoverage_pullback₁ {S T : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} T)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} T) (g : S ⟶ T) :
    (𝒰.pullback₁ g).presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S :=
  ((⟨𝒰, h𝒰⟩ : Scheme.fpqcPrecoverage.ZeroHypercover T).pullback₁ g).mem₀

/-! ### Morphisms glue along an fpqc covering family -/

section Gluing

variable {V : Scheme.{u}} (𝒱 : PreZeroHypercover.{v} V)

/-- Morphisms between two quasi-coherent modules are in bijection with the morphisms between their
canonical descent data for an fpqc covering family. -/
theorem bijective_toDescentData_map_of_mem_fpqcPrecoverage
    (h𝒱 : 𝒱.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} V)
    (A B : modulePullbackPseudofunctor.obj (.mk (op V))) (hA : A.IsQuasicoherent)
    (hB : B.IsQuasicoherent) :
    Function.Bijective
      ((modulePullbackPseudofunctor.toDescentData 𝒱.f).map : (A ⟶ B) → _) :=
  have := hA
  have := hB
  (Pseudofunctor.bijective_toDescentData_map_iff
      (F := modulePullbackPseudofunctor) 𝒱.f A B).mpr
    (isSheafFor_presheafHom_fpqc (S := V) A B 𝒱.f h𝒱)

/-- A morphism between pullbacks of quasi-coherent modules is determined by its pullbacks to the
members of an fpqc covering family. -/
theorem pullHom_ext_of_mem_fpqcPrecoverage
    (h𝒱 : 𝒱.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} V) {Z₁ Z₂ : Scheme.{u}}
    {M₁ : modulePullbackPseudofunctor.obj (.mk (op Z₁))}
    {M₂ : modulePullbackPseudofunctor.obj (.mk (op Z₂))} {g₁ : V ⟶ Z₁} {g₂ : V ⟶ Z₂}
    (hM₁ : (pullObj g₁ M₁).IsQuasicoherent) (hM₂ : (pullObj g₂ M₂).IsQuasicoherent)
    {ψ ψ' : pullObj g₁ M₁ ⟶ pullObj g₂ M₂}
    (h : ∀ k, pullHom ψ (𝒱.f k) (𝒱.f k ≫ g₁) (𝒱.f k ≫ g₂) rfl rfl =
      pullHom ψ' (𝒱.f k) (𝒱.f k ≫ g₁) (𝒱.f k ≫ g₂) rfl rfl) : ψ = ψ' :=
  pullHom_ext_of_injective 𝒱
    (bijective_toDescentData_map_of_mem_fpqcPrecoverage 𝒱 h𝒱 _ _ hM₁ hM₂).1 h

end Gluing

/-! ### Effectivity is local -/

section Refinement

variable {S : Scheme.{u}} {𝒰 : PreZeroHypercover.{v} S} {𝒲 : PreZeroHypercover.{w} S}
  (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S)
  (D : QuasicoherentDescentData 𝒰.f)
  {M : ∀ a, (SheafOfModules.isQuasicoherent (𝒲.X a).ringCatSheaf).FullSubcategory}

include h𝒰 in
/-- Morphisms between pullbacks of the modules `M a` to a scheme over `S` correspond to morphisms of
descent data for the base change of `𝒰`. -/
theorem bijective_toDescentData_pullback₁_map (a b : 𝒲.I₀) {V : Scheme.{u}} (q : V ⟶ S)
    (g₁ : V ⟶ 𝒲.X a) (g₂ : V ⟶ 𝒲.X b) :
    Function.Bijective ((modulePullbackPseudofunctor.toDescentData (𝒰.pullback₁ q).f).map :
      (pullObj g₁ (M a).obj ⟶ pullObj g₂ (M b).obj) → _) :=
  bijective_toDescentData_map_of_mem_fpqcPrecoverage (𝒰.pullback₁ q)
    (mem_fpqcPrecoverage_pullback₁ 𝒰 h𝒰 q) _ _
    (DCAG.Modules.isQuasicoherent_pullback g₁ _ (M a).property)
    (DCAG.Modules.isQuasicoherent_pullback g₂ _ (M b).property)

variable (e : ∀ a, (canonicalDescentFunctor (𝒰.pullback₁ (𝒲.f a)).f).obj (M a) ≅
    (pullFunctor (𝒰.homOverPullback₁ (𝒲.f a))).obj D)

/-- The isomorphism `e a`, as an isomorphism of descent data for sheaves of modules. -/
noncomputable def localDescentIso (a : 𝒲.I₀) :
    Pseudofunctor.DescentData.ofObj (F := modulePullbackPseudofunctor)
        (f := (𝒰.pullback₁ (𝒲.f a)).f) (M a).obj ≅
      (Pseudofunctor.DescentData.pullFunctor modulePullbackPseudofunctor
          (f := 𝒰.f) (p := 𝒲.f a) (f' := (𝒰.pullback₁ (𝒲.f a)).f)
          (α := (𝒰.homOverPullback₁ (𝒲.f a)).s₀) (p' := (𝒰.homOverPullback₁ (𝒲.f a)).h₀)
          (𝒰.homOverPullback₁ (𝒲.f a)).w₀).obj D.obj :=
  (ObjectProperty.ι _).mapIso (e a)

/-- The quasi-coherent descent datum for `𝒲` with the modules `M a`. -/
noncomputable def gluedDatum : QuasicoherentDescentData 𝒲.f where
  obj := Pseudofunctor.gluedDatum D.obj (localDescentIso D e)
    (bijective_toDescentData_pullback₁_map h𝒰)
  property a := (M a).property

/-- The glued descent datum for `𝒲` and the datum for `𝒰` agree on the fibre products. -/
noncomputable def pullFunctorGluedDatumIso :
    (pullFunctor (PreZeroHypercover.productFamilyFst 𝒰 𝒲)).obj (gluedDatum h𝒰 D e) ≅
      (pullFunctor (PreZeroHypercover.productFamilySnd 𝒰 𝒲)).obj D :=
  ObjectProperty.isoMk _ (Pseudofunctor.pullFunctorGluedDatumIso D.obj (localDescentIso D e)
    (bijective_toDescentData_pullback₁_map h𝒰))

include h𝒰 in
/-- Let `𝒰` and `𝒲` be fpqc covering families of `S`. If the quasi-coherent descent data for `𝒲` and
for the base changes of `𝒰` to the members of `𝒲` are effective, then so are those for `𝒰`. -/
theorem isEffective_of_pullback₁ (h𝒲 : 𝒲.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S)
    (hE : ∀ E : QuasicoherentDescentData 𝒲.f, E.IsEffective)
    (hloc : ∀ a (E : QuasicoherentDescentData (𝒰.pullback₁ (𝒲.f a)).f), E.IsEffective) :
    D.IsEffective := by
  choose M e using fun a ↦ hloc a ((pullFunctor (𝒰.homOverPullback₁ (𝒲.f a))).obj D)
  refine isEffective_of_isEffective_pullFunctor_obj_of_mem_fpqcPrecoverage
    (PreZeroHypercover.productFamilySnd 𝒰 𝒲) ?_
    (isEffective_of_iso_pullFunctor_obj (PreZeroHypercover.productFamilyFst 𝒰 𝒲) (hE _)
      (pullFunctorGluedDatumIso h𝒰 D fun a ↦ (e a).some))
  exact ((⟨𝒲, h𝒲⟩ : Scheme.fpqcPrecoverage.ZeroHypercover S).bind fun a ↦
    (⟨𝒰, h𝒰⟩ : Scheme.fpqcPrecoverage.ZeroHypercover S).pullback₁ (𝒲.f a)).mem₀

end Refinement

end QuasicoherentDescentData

end AlgebraicGeometry

end
