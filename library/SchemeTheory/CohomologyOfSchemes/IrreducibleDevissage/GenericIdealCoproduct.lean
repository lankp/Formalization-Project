/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericIdealCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherentExtension.IdealPowerExtension
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericFreeNeighbourhood

/-!
# Sums of an ideal in a coherent module on an integral scheme

Let `Z` be an integral Noetherian scheme with generic point `ξ`.

## Main results

* `IrreducibleDevissage.exists_idealCoproduct_mono_isIso_near_genericPoint`: every coherent module
  on `Z` contains a direct sum of copies of a coherent ideal, with equality on a neighbourhood of
  `ξ`.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPowerSmul
open DCAG.AlgebraicGeometry.IntegralReduction (isIso_app_of_isIso_restrictFunctor_map)

universe u

namespace DCAG.AlgebraicGeometry.IrreducibleDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {Z : Scheme.{u}}

/-! ### A functor preserving coproducts turns a family of isomorphisms into one -/

/-- Let `F` be a functor which preserves two coproducts.  If the images of the components of a
homomorphism of these coproducts are isomorphisms, then so is its image. -/
lemma isIso_map_sigmaMap {C : Type*} [Category C] {D : Type*} [Category D]
    (E : C ⥤ D) {J : Type} {F G : J → C} [HasCoproduct F] [HasCoproduct G]
    [HasCoproductsOfShape J D] [PreservesColimit (Discrete.functor F) E]
    [PreservesColimit (Discrete.functor G) E] (f : ∀ j, F j ⟶ G j)
    (hf : ∀ j, IsIso (E.map (f j))) : IsIso (E.map (CategoryTheory.Limits.Sigma.map f)) := by
  have h : E.map (CategoryTheory.Limits.Sigma.map f) = (PreservesCoproduct.iso E F).hom ≫
      (CategoryTheory.Limits.Sigma.map (fun j => E.map (f j))) ≫
        (PreservesCoproduct.iso E G).inv := by
    apply (cancel_epi (PreservesCoproduct.iso E F).inv).mp
    simp only [Iso.inv_hom_id_assoc]
    refine Sigma.hom_ext _ _ fun j => ?_
    simp only [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc,
      Sigma.ι_map_assoc, ι_comp_sigmaComparison]
    rw [← E.map_comp, Sigma.ι_map, E.map_comp]
  rw [h]
  infer_instance

/-! ### Morphisms into the structure sheaf of an integral scheme -/

/-- On an integral scheme, the restriction of functions to a nonempty open is injective, for the
structure sheaf as a module. -/
private lemma unit_val_map_injective [IsIntegral Z] {V W : Z.Opens} (i : W ⟶ V) [Nonempty W] :
    Function.Injective ((SheafOfModules.unit Z.ringCatSheaf).val.map i.op) :=
  map_injective_of_isIntegral (X := Z) i

/-- Two homomorphisms from a module to the structure sheaf of an integral scheme are equal if they
agree on a nonempty open. -/
private lemma hom_eq_of_app_eq_unit [IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) (U : Z.Opens) (hξU : ξ ∈ U)
    {A : Z.Modules} {f g : A ⟶ SheafOfModules.unit Z.ringCatSheaf}
    (h : ∀ W : Z.Opens, W ≤ U → f.app W = g.app W) : f = g := by
  refine Scheme.Modules.hom_ext f g fun V => ?_
  by_cases hξV : ξ ∈ V
  · have hne : Nonempty (V ⊓ U : Z.Opens) := ⟨⟨ξ, ⟨hξV, hξU⟩⟩⟩
    ext s
    refine unit_val_map_injective (homOfLE (inf_le_left : V ⊓ U ≤ V)) ?_
    rw [← AlgebraicGeometry.app_apply_map f (homOfLE (inf_le_left : V ⊓ U ≤ V)) s,
      ← AlgebraicGeometry.app_apply_map g (homOfLE (inf_le_left : V ⊓ U ≤ V)) s]
    exact ConcreteCategory.congr_hom (h (V ⊓ U) inf_le_right) _
  · obtain rfl : V = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hξV ((hξ.mem_open_set_iff V.isOpen).2 ⟨x, Set.mem_univ x, hx⟩)
    ext s
    exact @Subsingleton.elim Γ(Z, ⊥) inferInstance _ _

/-- Two homomorphisms from a module to a direct sum of copies of an ideal of an integral scheme are
equal if they agree on a nonempty open. -/
private lemma hom_eq_of_app_eq_idealCoproduct [IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) (U : Z.Opens) (hξU : ξ ∈ U)
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule) (r : ℕ) {A : Z.Modules}
    {f g : A ⟶ ∐ fun _ : Fin r => I.toSheafOfModules}
    (h : ∀ W : Z.Opens, W ≤ U → f.app W = g.app W) : f = g := by
  have key : ∀ k : (∐ fun _ : Fin r => I.toSheafOfModules) ⟶
      SheafOfModules.unit Z.ringCatSheaf, f ≫ k = g ≫ k := by
    intro k
    refine hom_eq_of_app_eq_unit ξ hξ U hξU fun W hW => ?_
    exact congrArg (fun m => m ≫ Scheme.Modules.Hom.app (X := Z) k W) (h W hW)
  have : HasFiniteBiproducts Z.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let H : Fin r → Z.Modules := fun _ => I.toSheafOfModules
  let e := (biproduct.isoCoproduct H).symm ≪≫ biproduct.isoProduct H
  apply (cancel_mono e.hom).mp
  refine Limits.Pi.hom_ext _ _ fun j => (cancel_mono I.ι).mp ?_
  exact (Category.assoc f (e.hom ≫ Pi.π H j) I.ι).trans
    ((key _).trans (Category.assoc g (e.hom ≫ Pi.π H j) I.ι).symm)

/-- A homomorphism from a direct sum of copies of an ideal of an integral scheme is a monomorphism
if it is an isomorphism on a nonempty open. -/
private lemma mono_of_isIso_restrictFunctor_idealCoproduct [IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) (U : Z.Opens) (hξU : ξ ∈ U)
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule) (r : ℕ) {G : Z.Modules}
    (β : (∐ fun _ : Fin r => I.toSheafOfModules) ⟶ G)
    (hβ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map β)) : Mono β := by
  refine ⟨fun {A} f g hfg => hom_eq_of_app_eq_idealCoproduct ξ hξ U hξU I r fun W hW => ?_⟩
  have hiso : IsIso (Scheme.Modules.Hom.app (X := Z) β W) :=
    isIso_app_of_isIso_restrictFunctor_map β U hβ W hW
  exact (cancel_mono (Scheme.Modules.Hom.app (X := Z) β W)).mp
    (congrArg (fun k : A ⟶ G => Scheme.Modules.Hom.app (X := Z) k W) hfg)

/-! ### Submodules that are sums of an ideal, on an integral scheme -/

/-- Let `ℐ` be the ideal of the complement of `U` and `𝓕` isomorphic to `𝒪^{⊕ r}`.  There is a
morphism `(ℐⁿ)^{⊕ r} ⟶ ℐⁿ 𝓕` which is an isomorphism on `U`. -/
private lemma exists_sigma_idealPowSmul_hom [IsNoetherian Z] (U : Z.Opens) (n r : ℕ)
    (F : Z.Modules) [F.IsQuasicoherent]
    (e : (∐ fun _ : Fin r => SheafOfModules.unit Z.ringCatSheaf) ≅ F) :
    ∃ a : (∐ fun _ : Fin r => (idealPowSmul (closedIdeal ⟨(U : Set Z)ᶜ,
        isClosed_compl_iff.mpr U.2⟩) n (SheafOfModules.unit Z.ringCatSheaf)).toSheafOfModules) ⟶
      (idealPowSmul (closedIdeal ⟨(U : Set Z)ᶜ, isClosed_compl_iff.mpr U.2⟩) n
        F).toSheafOfModules, IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) := by
  have : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  have : (SheafOfModules.unit Z.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_isCoherent _
  set J := closedIdeal ⟨(U : Set Z)ᶜ, isClosed_compl_iff.mpr U.2⟩
  set I := idealPowSmul J n (SheafOfModules.unit Z.ringCatSheaf)
  let a : (∐ fun _ : Fin r => I.toSheafOfModules) ⟶ (idealPowSmul J n F).toSheafOfModules :=
    Sigma.desc (fun j => idealPowSmulMap J n
      (Sigma.ι (fun _ : Fin r => SheafOfModules.unit Z.ringCatSheaf) j ≫ e.hom))
  have ha : a ≫ (idealPowSmul J n F).ι =
      CategoryTheory.Limits.Sigma.map (fun _ : Fin r => I.ι) ≫ e.hom := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc]
    exact idealPowSmulMap_comp_ι J n _
  let R := Scheme.Modules.restrictFunctor U.ι
  have : IsIso (R.map (idealPowSmul J n F).ι) := isIso_restrictFunctor_map_idealPowSmul_ι U n F
  have hs : IsIso (R.map (CategoryTheory.Limits.Sigma.map (fun _ : Fin r => I.ι))) :=
    isIso_map_sigmaMap _ _ fun _ => isIso_restrictFunctor_map_idealPowSmul_ι U n _
  have h : R.map a ≫ R.map (idealPowSmul J n F).ι =
      R.map (CategoryTheory.Limits.Sigma.map (fun _ : Fin r => I.ι)) ≫ R.map e.hom :=
    (Functor.map_comp _ a (idealPowSmul J n F).ι).symm.trans
      ((congrArg R.map ha).trans (Functor.map_comp _ _ _))
  have : IsIso (R.map a ≫ R.map (idealPowSmul J n F).ι) := by
    rw [h]
    exact IsIso.comp_isIso' hs (inferInstanceAs (IsIso (R.mapIso e).hom))
  exact ⟨a, IsIso.of_isIso_comp_right _ (R.map (idealPowSmul J n F).ι)⟩

/-- Let `𝒢` be a coherent module on an integral Noetherian scheme which is free of rank `r` on a
neighbourhood `U` of the generic point.  There are a coherent ideal `ℐ` and a monomorphism `ℐ^{⊕ r}
⟶ 𝒢` which is an isomorphism on `U`. -/
theorem exists_idealCoproduct_mono_isIso_of_free [IsNoetherian Z] [IsIntegral Z]
    (G : Z.Modules) [G.IsCoherent] (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z))
    (r : ℕ) (U : Z.Opens) (hξU : ξ ∈ U)
    (hFr : (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r))).IsCoherent)
    (eC : (∐ fun _ : Fin r => SheafOfModules.unit Z.ringCatSheaf) ≅
      SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r)))
    (eU : (Scheme.Modules.restrictFunctor U.ι).obj
        (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r))) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj G) :
    ∃ I : (SheafOfModules.unit Z.ringCatSheaf).Submodule,
      I.toSheafOfModules.IsCoherent ∧
      ∃ β : (∐ fun _ : Fin r => I.toSheafOfModules) ⟶ G, Mono β ∧
        IsIso ((Scheme.Modules.restrictFunctor U.ι).map β) := by
  have hGqc : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  have hunit : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  have hFrqc : (SheafOfModules.free.{u} (R := Z.ringCatSheaf)
      (ULift.{u} (Fin r))).IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent _
  obtain ⟨n, ψ, hψ⟩ := exists_idealPowSmul_hom_restrict _ G U eU.hom
  obtain ⟨a, ha⟩ := exists_sigma_idealPowSmul_hom U n r _ eC
  have hψiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map ψ) := by
    rw [← hψ]
    have := isIso_restrictFunctor_map_idealPowSmul_ι U n
      (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r)))
    infer_instance
  have hβ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (a ≫ ψ)) := by
    rw [show (Scheme.Modules.restrictFunctor U.ι).map (a ≫ ψ) = _ ≫ _ from
      Functor.map_comp (Scheme.Modules.restrictFunctor U.ι) a ψ]
    infer_instance
  exact ⟨_, isCoherent_idealPowSmul _ n _, a ≫ ψ,
    mono_of_isIso_restrictFunctor_idealCoproduct ξ hξ U hξU _ r (a ≫ ψ) hβ, hβ⟩

/-- For a coherent module `𝒢` on an integral Noetherian scheme there are a coherent ideal `ℐ`, an
`r`, and a monomorphism `ℐ^{⊕ r} ⟶ 𝒢` which is an isomorphism on a neighbourhood of the generic
point. -/
theorem exists_idealCoproduct_mono_isIso_near_genericPoint [AlgebraicGeometry.IsNoetherian Z]
    [IsIntegral Z] (G : Z.Modules) [G.IsCoherent] (ξ : Z)
    (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    ∃ (r : ℕ) (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsCoherent ∧
      ∃ β : (∐ fun _ : Fin r => I.toSheafOfModules) ⟶ G, Mono β ∧
        ∃ V : Z.Opens, ξ ∈ V ∧ IsIso ((Scheme.Modules.restrictFunctor V.ι).map β) := by
  have hZln : IsLocallyNoetherian Z := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  obtain ⟨r, U, hξU, ⟨eU⟩⟩ := exists_isIso_restrictFunctor_free_near_genericPoint G ξ hξ
  obtain ⟨I, hI, β, hβ, hβiso⟩ := exists_idealCoproduct_mono_isIso_of_free G ξ hξ r U hξU
    (isCoherent_free_ulift r) (freeCoproductIso Z r) eU
  exact ⟨r, I, hI, β, hβ, U, hξU, hβiso⟩

end DCAG.AlgebraicGeometry.IrreducibleDevissage

end
