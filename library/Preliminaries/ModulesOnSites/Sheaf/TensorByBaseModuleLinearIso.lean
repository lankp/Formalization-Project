/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModuleLinearIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModule

/-!
# Locally bijective morphisms on a generating family of objects
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct
open DCAG.PresheafOfModules.ChangeOfRings

universe v u w

namespace DCAG.Presheaf

variable {C : Type u} [Category.{v} C]

section LocalBijectivity

variable (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ G)
  (P : C → Prop)
  (hcov : ∀ X : C, Sieve.generate (fun {W : C} (_ : W ⟶ X) ↦ P W) ∈ J X)

include hcov

/-- A morphism that is injective on sections over a family of objects that cover all others is
locally injective. -/
theorem isLocallyInjective_of_injective_app
    (hinj : ∀ W : C, P W → Function.Injective (φ.app (op W))) :
    Presheaf.IsLocallyInjective J φ where
  equalizerSieve_mem {X} x y h := by
    refine J.superset_covering ?_ (hcov X.unop)
    rintro Z g ⟨W, i, f, hW, rfl⟩
    change F.map (i ≫ f).op x = F.map (i ≫ f).op y
    rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine congrArg (F.map i.op) (hinj W hW ?_)
    rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply φ, h]

/-- A morphism that is surjective on sections over a family of objects that cover all others is
locally surjective. -/
theorem isLocallySurjective_of_surjective_app
    (hsurj : ∀ W : C, P W → Function.Surjective (φ.app (op W))) :
    Presheaf.IsLocallySurjective J φ where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (hcov U)
    rintro Z g ⟨W, i, f, hW, rfl⟩
    obtain ⟨t, ht⟩ := hsurj W hW (G.map f.op s)
    refine ⟨F.map i.op t, ?_⟩
    rw [NatTrans.naturality_apply φ, ht, op_comp, G.map_comp, ConcreteCategory.comp_apply]

end LocalBijectivity

end DCAG.Presheaf

namespace DCAG.TensorByBaseModule

open DCAG.Presheaf (isLocallyInjective_of_injective_app isLocallySurjective_of_surjective_app)

variable {C : Type u} [Category.{v} C]

section Site

variable (R : Type w) [CommRing R] {U₀ : C} (hU₀ : IsTerminal U₀)
  (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})
  (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (α : R →+* O.obj.obj (op U₀))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The rings of sections of `O` are commutative. -/
local instance commRingRingSheafObj (X : Cᵒᵖ) : CommRing ((ringSheaf J O).obj.obj X) :=
  inferInstanceAs (CommRing (O.obj.obj X))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The multiplication of sections of `O` is commutative. -/
local instance isMulCommutativeRingSheafObj (X : Cᵒᵖ) :
    IsMulCommutative ((ringSheaf J O).obj.obj X) :=
  inferInstanceAs (IsMulCommutative (O.obj.obj X))

end Site

end DCAG.TensorByBaseModule
