/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/InternalHomInjectiveSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.InternalHomInjectiveComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SupportedSubmoduleExtension
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Sections of the internal Hom into an injective module

Let `(X, 𝒪_X)` be a ringed space, `A` an `𝒪_X`-module and `I` an injective `𝒪_X`-module. Every
section of `𝓗om(A, I)` over an open `U` is the restriction of a morphism `A ⟶ I`. So the global
sections of `𝓗om(A, I)` are the morphisms `A ⟶ I`, and `𝓗om(A, I)` is flasque.

## Main definitions

* `DCAG.SheafHomInjective.sectionOf`: the section of `𝓗om(A, I)` over `U` given by a morphism `A ⟶
  I`.

## Main results

* `DCAG.SheafHomInjective.sectionOf_top_injective`,
  `DCAG.SheafHomInjective.sectionOf_top_surjective`: morphisms `A ⟶ I` are global sections.
* `DCAG.SheafHomInjective.isFlasque_toSheaf_internalHom`: `𝓗om(A, I)` is flasque.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.InternalHom DCAG.PresheafOfModules.InternalHom

universe u

namespace DCAG.SheafHomInjective

variable {X : Type u} [TopologicalSpace X]
    {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The section of `𝓗om(A, I)` over `U` given by a morphism `A ⟶ I`; reducible, so that the API of
the restriction functor applies. -/
abbrev sectionOf {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (U : Opens X)
    (g : A ⟶ I) : ((SH O A).obj I).val.obj (op U) :=
  (restrFun O.obj U).map g.val

/-- The restriction of `sectionOf U g` to `V ⊆ U` is `sectionOf V g`. -/
theorem map_sectionOf {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    {U V : Opens X} (h : V ≤ U) (g : A ⟶ I) :
    ((SH O A).obj I).val.map (homOfLE h).op (sectionOf U g) = sectionOf V g :=
  rfl

/-- A section over `W` of `𝓗om(A, I)` that agrees with `ψ : A ⟶ I` on the opens of `W` is `sectionOf
W ψ`. -/
theorem sectionOf_eq_of_agree {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    {W : Opens X} (β : ((SH O A).obj I).val.obj (op W)) (ψ : A ⟶ I)
    (hψ : ∀ (V : Opens X) (hV : V ≤ W) (s : A.val.obj (op V)),
      ψ.val.app (op V) s = β.app (op (Over.mk (homOfLE hV))) s) :
    sectionOf W ψ = β :=
  PresheafOfModules.hom_ext fun Z ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    hψ Z.unop.left (leOfHom Z.unop.hom) x

/-- Every section of `𝓗om(A, I)` over an open, with `I` injective, is given by a morphism `A ⟶ I`.
-/
theorem exists_sectionOf_eq {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    [Injective I] {W : Opens X} (β : ((SH O A).obj I).val.obj (op W)) :
    ∃ ψ : A ⟶ I, sectionOf W ψ = β := by
  let R' := (DCAG.SheafOfModules.Tensor.ringSheaf O).over W
  let φ : A.over W ⟶ I.over W := (SheafOfModules.fullyFaithfulForget R').preimage β
  have hφ : φ.val = β := (SheafOfModules.fullyFaithfulForget R').map_preimage (X := A.over W)
    (Y := I.over W) β
  obtain ⟨ψ, hψ⟩ := DCAG.SupportedExtension.exists_extension_of_injective A I W φ
  refine ⟨ψ, sectionOf_eq_of_agree β ψ fun V hV s ↦ ?_⟩
  exact (hψ V hV s).trans
    (congrArg (fun z : (A.over W).val ⟶ (I.over W).val ↦ z.app (op (Over.mk (homOfLE hV))) s) hφ)

/-- A morphism `A ⟶ I` is determined by its global section of `𝓗om(A, I)`. -/
theorem sectionOf_top_injective
    {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} :
    Function.Injective (sectionOf (A := A) (I := I) ⊤) := fun _ _ h ↦
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V ↦
    congrArg (fun α : (restrFun O.obj ⊤).obj A.val ⟶ (restrFun O.obj ⊤).obj I.val ↦
      α.app (op (Over.mk (homOfLE (le_top : V.unop ≤ ⊤))))) h

/-- Every global section of `𝓗om(A, I)` with `I` injective is a morphism `A ⟶ I`. -/
theorem sectionOf_top_surjective
    {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} [Injective I] :
    Function.Surjective (sectionOf (A := A) (I := I) ⊤) :=
  fun β ↦ exists_sectionOf_eq β

/-- The internal Hom into an injective module is flasque. See also [SGA, 4 V 4.10]. -/
@[sga "2 VI 1.5"]
theorem isFlasque_toSheaf_internalHom
    (A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) [Injective I] :
    TopCat.Sheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf O)).obj
        ((SH O A).obj I)) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro β
    obtain ⟨ψ, rfl⟩ := exists_sectionOf_eq (A := A) (I := I) (W := V.unop) β
    exact ⟨sectionOf U.unop ψ, map_sectionOf (O := O) (leOfHom i.unop) ψ⟩

end DCAG.SheafHomInjective
