/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentCoprod.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FreePowerSheaf

/-!
# Presentations of coproducts of sheaves of modules

## Main definitions

* `SheafOfModules.Presentation.coprod`: the presentation of a coproduct of sheaves of modules with
  presentations.
* `SheafOfModules.QuasicoherentData.coprod`: quasi-coherent data of a coproduct.

## References

* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

universe w u v₁ u₁

open CategoryTheory Limits

namespace CategoryTheory.Limits

variable {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D] {β : Type w} {A B M : β → D}
  [HasCoproduct A] [HasCoproduct B] [HasCoproduct M] (f : ∀ b, A b ⟶ B b) (g : ∀ b, B b ⟶ M b)

/-- A coproduct of zero composites is zero. -/
lemma sigmaMap_comp_sigmaMap_eq_zero (hfg : ∀ b, f b ≫ g b = 0) :
    Sigma.map f ≫ Sigma.map g = 0 := by
  rw [Sigma.map_comp_map]
  ext b
  simp [hfg b]

/-- A coproduct of cokernels is the cokernel of the coproduct. -/
noncomputable def isCokernelSigmaMap {hfg : ∀ b, f b ≫ g b = 0}
    (h : ∀ b, IsColimit (CokernelCofork.ofπ (g b) (hfg b))) :
    IsColimit (CokernelCofork.ofπ (f := Sigma.map f) (Sigma.map g)
      (sigmaMap_comp_sigmaMap_eq_zero f g hfg)) := by
  have hc : ∀ (s : CokernelCofork (Sigma.map f)) (b : β),
      f b ≫ Sigma.ι B b ≫ Cofork.π s = 0 := fun s b => by
    rw [← Category.assoc, ← Sigma.ι_map, Category.assoc, CokernelCofork.condition, comp_zero]
  have key : ∀ (s : CokernelCofork (Sigma.map f)) (b : β),
      g b ≫ (h b).desc (CokernelCofork.ofπ (Sigma.ι B b ≫ Cofork.π s) (hc s b)) =
        Sigma.ι B b ≫ Cofork.π s := fun s b => Cofork.IsColimit.π_desc (h b)
  refine Cofork.IsColimit.mk _
    (fun s => Sigma.desc fun b => (h b).desc (CokernelCofork.ofπ _ (hc s b)))
    (fun s => Sigma.hom_ext _ _ fun b => ?_) (fun s m hm => Sigma.hom_ext _ _ fun b => ?_)
  · rw [Cofork.π_ofπ, Sigma.ι_map_assoc, Sigma.ι_comp_desc, key s b]
  · have hm' : Sigma.map g ≫ m = Cofork.π s := by rw [← hm, Cofork.π_ofπ]
    rw [Sigma.ι_comp_desc]
    refine Cofork.IsColimit.hom_ext (h b) ?_
    rw [Cofork.π_ofπ, key s b, ← hm', Sigma.ι_map_assoc]

end CategoryTheory.Limits

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-! ### The morphism of free sheaves of modules underlying a presentation -/

section Presentation

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} R}

/-- The morphism `free relations.I ⟶ free generators.I` of a presentation. -/
noncomputable def Presentation.relationsHom (p : M.Presentation) :
    free (R := R) p.relations.I ⟶ free (R := R) p.generators.I :=
  (freeHomEquiv _).symm p.relations.s ≫ kernel.ι p.generators.π

/-- `Presentation.relationsHom` followed by the generators' projection `π` is zero. -/
@[simp]
lemma Presentation.relationsHom_comp_π (p : M.Presentation) :
    p.relationsHom ≫ p.generators.π = 0 := by
  simp [Presentation.relationsHom]

/-- `SheafOfModules.Presentation.isColimit` written with `SheafOfModules.Presentation.relationsHom`.
-/
noncomputable def Presentation.isColimitRelationsHom (p : M.Presentation) :
    IsColimit (CokernelCofork.ofπ (f := p.relationsHom) p.generators.π
      p.relationsHom_comp_π) :=
  p.isColimit

end Presentation

/-! ### A coproduct of presentations -/

section Coprod

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {ι : Type u} {P : ι → SheafOfModules.{u} R} [HasCoproduct P]

/-- The presentation of a coproduct of sheaves of modules with presentations. -/
noncomputable def Presentation.coprod (p : ∀ n, (P n).Presentation)
    [HasCoproduct fun n => free (R := R) (p n).relations.I]
    [HasCoproduct fun n => free (R := R) (p n).generators.I] :
    (∐ P).Presentation :=
  presentationOfIsCokernelFree
    ((freeSigmaIso (O := R) fun n => (p n).relations.I).inv ≫
      Limits.Sigma.map (fun n => (p n).relationsHom) ≫
        (freeSigmaIso (O := R) fun n => (p n).generators.I).hom)
    ((freeSigmaIso (O := R) fun n => (p n).generators.I).inv ≫
      Limits.Sigma.map fun n => (p n).generators.π)
    (by
      have h0 := sigmaMap_comp_sigmaMap_eq_zero (fun n => (p n).relationsHom)
        (fun n => (p n).generators.π) fun n => (p n).relationsHom_comp_π
      simp [h0])
    (by
      refine IsCokernel.ofIso _
        (isCokernelSigmaMap (fun n => (p n).relationsHom) (fun n => (p n).generators.π)
          fun n => (p n).isColimitRelationsHom) _ (freeSigmaIso _) (freeSigmaIso _)
          (Iso.refl _) ?_ ?_ <;>
        simp)

end Coprod

/-! ### Quasi-coherence of a coproduct -/

section Quasicoherent

variable [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Quasi-coherent data of a sheaf of modules that is a coproduct of sheaves of modules with
presentations over each member of a family of objects that covers the site. -/
noncomputable def QuasicoherentData.ofCoprodPresentations (M : SheafOfModules.{u} R) {I : Type w}
    (X : I → C) (hX : J.CoversTop X) {ι : I → Type u}
    (Q : ∀ i, ι i → SheafOfModules.{u} (R.over (X i))) [∀ i, HasCoproduct (Q i)]
    (p : ∀ (i : I) (n : ι i), (Q i n).Presentation)
    (e : ∀ i, (∐ Q i) ≅ M.over (X i)) :
    QuasicoherentData.{w} M where
  I := I
  X := X
  coversTop := hX
  presentation i := (Presentation.coprod (p i)).ofIsIso (e i).hom

variable {ι : Type u} {P : ι → SheafOfModules.{u} R} [HasCoproduct P]

/-- `SheafOfModules.QuasicoherentData.ofCoprodPresentations` for the coproduct of a family of
sheaves of modules on the site itself, with the summands over `X i` the restrictions of the `P n`.
-/
noncomputable def QuasicoherentData.coprod {I : Type w} (X : I → C) (hX : J.CoversTop X)
    (p : ∀ (i : I) (n : ι), ((P n).over (X i)).Presentation)
    (e : ∀ i, (∐ fun n => (P n).over (X i)) ≅ (∐ P).over (X i)) :
    QuasicoherentData.{w} (∐ P) :=
  QuasicoherentData.ofCoprodPresentations _ X hX (fun i n => (P n).over (X i)) p e

end Quasicoherent

end SheafOfModules

end
