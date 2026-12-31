/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UniqueCompApp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.UniqueComp

/-!
# Components of the comparison of two composite left adjoints
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₁' C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₁'] [Category* C₂]
  {Ef : C₀ ⥤ C₁'} {Ei : C₁' ⥤ C₀} {B : C₁' ⥤ C₂} {V : C₂ ⥤ C₁'}
  {Fu : C₀ ⥤ C₁} {U : C₁ ⥤ C₀} {Sf : C₁ ⥤ C₂} {Si : C₂ ⥤ C₁}

/-- For adjunctions `Ef ⊣ Ei`, `B ⊣ V`, `Fu ⊣ U`, `Sf ⊣ Si` and `δ : Si ⋙ U ≅ V ⋙ Ei`, the component
at `K` of the comparison of the left adjoints `Ef ⋙ B` and `Fu ⋙ Sf` of `V ⋙ Ei`, in terms of the
units, `δ` and the counits. -/
theorem leftAdjointUniq_comp_ofNatIsoRight_hom_app
    (adjE : Ef ⊣ Ei) (adjB : B ⊣ V) (adjF : Fu ⊣ U) (adjS : Sf ⊣ Si)
    (δ : Si ⋙ U ≅ V ⋙ Ei) (K : C₀) :
    ((adjE.comp adjB).leftAdjointUniq ((adjF.comp adjS).ofNatIsoRight δ)).hom.app K =
      B.map (Ef.map (adjF.unit.app K)) ≫
        B.map (Ef.map (U.map (adjS.unit.app (Fu.obj K)))) ≫
          B.map (Ef.map (δ.hom.app (Sf.obj (Fu.obj K)))) ≫
            B.map (adjE.counit.app (V.obj (Sf.obj (Fu.obj K)))) ≫
              adjB.counit.app (Sf.obj (Fu.obj K)) := by
  rw [← leftAdjointUniq_inv_app, leftAdjointUniq_ofNatIsoRight_comp,
    leftAdjointCompIso_inv_app, comp_counit_app]
  rfl

end CategoryTheory.Adjunction

end
