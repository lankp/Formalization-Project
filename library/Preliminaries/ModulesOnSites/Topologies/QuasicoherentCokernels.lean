/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentCokernels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# Global presentations of cokernels

## Main results

* `SheafOfModules.IsQuasicoherentOnSite.of_iso`: quasi-coherence is invariant under isomorphisms.
* `SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_lift`: a cokernel of a
  morphism between sheaves of modules has a global presentation, under conditions on the source and
  the target.

## References

* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}

/-- The lift of a morphism of sheaves of modules to a larger universe. -/
noncomputable def uliftForPresentationMap {M N : SheafOfModules.{m} R} (f : M ⟶ N) :
    uliftForPresentation.{u, v, r, m, t} M ⟶ uliftForPresentation.{u, v, r, m, t} N where
  val :=
    { app := fun X ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ULift.up (f.val.app X x.down)
          map_add' := fun x y ↦ congrArg ULift.up (map_add (f.val.app X).hom x.down y.down)
          map_smul' := fun a x ↦ congrArg ULift.up (map_smul (f.val.app X).hom a x.down) }
      naturality := fun {X Y} g ↦ by
        apply ModuleCat.hom_ext
        ext x
        exact congrArg ULift.up
          (congrArg (fun k : ModuleCat.Hom (M.val.obj X) _ ↦ k.hom x.down)
            (f.val.naturality g)) }

/-- On sections over `X`, `uliftForPresentationMap f` sends `x` to the lift of
`f.val.app X x.down`. -/
@[simp]
theorem uliftForPresentationMap_val_app_apply {M N : SheafOfModules.{m} R} (f : M ⟶ N)
    (X : Cᵒᵖ) (x : ULift.{t} (M.val.obj X)) :
    (uliftForPresentationMap.{u, v, r, m, t} f).val.app X x =
      ULift.up (f.val.app X x.down) :=
  rfl

/-- `uliftForPresentationMap` sends the identity morphism to the identity morphism. -/
@[simp]
theorem uliftForPresentationMap_id (M : SheafOfModules.{m} R) :
    uliftForPresentationMap.{u, v, r, m, t} (𝟙 M) = 𝟙 _ := by
  ext X x
  exact ULift.ext rfl

/-- `uliftForPresentationMap` sends a composite to the composite of the images. -/
@[simp]
theorem uliftForPresentationMap_comp {M N P : SheafOfModules.{m} R} (f : M ⟶ N) (g : N ⟶ P) :
    uliftForPresentationMap.{u, v, r, m, t} (f ≫ g) =
      uliftForPresentationMap.{u, v, r, m, t} f ≫ uliftForPresentationMap.{u, v, r, m, t} g := by
  ext X x
  exact ULift.ext rfl

/-- The lift of an isomorphism of sheaves of modules to a larger universe. -/
@[simps]
noncomputable def uliftForPresentationMapIso {M N : SheafOfModules.{m} R} (e : M ≅ N) :
    uliftForPresentation.{u, v, r, m, t} M ≅ uliftForPresentation.{u, v, r, m, t} N where
  hom := uliftForPresentationMap.{u, v, r, m, t} e.hom
  inv := uliftForPresentationMap.{u, v, r, m, t} e.inv
  hom_inv_id := by rw [← uliftForPresentationMap_comp, e.hom_inv_id, uliftForPresentationMap_id]
  inv_hom_id := by rw [← uliftForPresentationMap_comp, e.inv_hom_id, uliftForPresentationMap_id]

/-- A sheaf of modules isomorphic to one with a global presentation has a global presentation. -/
theorem HasGlobalPresentation.of_iso {M N : SheafOfModules.{m} R} (e : M ≅ N)
    (h : HasGlobalPresentation M) : HasGlobalPresentation N := by
  obtain ⟨I, K, P, Q, ι, κ, hP, hQ, a, b, hab, ⟨hb⟩⟩ := h
  refine ⟨I, K, P, Q, ι, κ, hP, hQ, a, b ≫ (uliftForPresentationMapIso e).hom, ?_, ⟨?_⟩⟩
  · rw [← Category.assoc, hab, zero_comp]
  · exact hb.ofIsoColimit (Cofork.ext (uliftForPresentationMapIso e) rfl)

/-- Quasi-coherence of a sheaf of modules on a site is invariant under isomorphism: restriction
to a slice site is a functor, so an isomorphism restricts to one on every member of a
covering. -/
theorem IsQuasicoherentOnSite.of_iso {M N : SheafOfModules.{m} R} (e : M ≅ N)
    (h : M.IsQuasicoherentOnSite) : N.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    obtain ⟨I, V, f, hcover, hpres⟩ := h.locally_hasGlobalPresentation U
    exact ⟨I, V, f, hcover,
      fun i ↦ .of_iso ((SheafOfModules.overFunctor R (V i)).mapIso e) (hpres i)⟩

/-- The class of quasi-coherent sheaves of modules on a site is closed under isomorphisms. -/
instance : (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderIsomorphisms where
  of_iso e h := IsQuasicoherentOnSite.of_iso e h

end SheafOfModules

namespace CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D]

/-- The map `Q ⊞ F ⟶ P` assembled from `a : Q ⟶ P` and a lift `l : F ⟶ P` of `p ≫ f` along a
cokernel `b : P ⟶ N` of `a` is killed by `b` followed by any map killing `f`. -/
theorem coprod_desc_comp_comp_eq_zero {Q P N M T F : D} {a : Q ⟶ P} {b : P ⟶ N} {f : M ⟶ N}
    {π : N ⟶ T} {p : F ⟶ M} {l : F ⟶ P} [HasBinaryCoproduct Q F] (hab : a ≫ b = 0)
    (hfπ : f ≫ π = 0) (hl : l ≫ b = p ≫ f) : coprod.desc a l ≫ b ≫ π = 0 := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_desc_assoc, ← Category.assoc, hab, zero_comp, comp_zero]
  · rw [coprod.inr_desc_assoc, ← Category.assoc, hl, Category.assoc, hfπ, comp_zero, comp_zero]

/-- Let `b : P ⟶ N` be a cokernel of `a : Q ⟶ P`, `π : N ⟶ T` a cokernel of `f : M ⟶ N` and `p : F ⟶
M` an epimorphism. If `p ≫ f` lifts to `l : F ⟶ P`, then `b ≫ π` is a cokernel of the map `Q ⨿ F ⟶
P` of `a` and `l`. -/
noncomputable def isColimitCokernelCoforkCompOfLift {Q P N M T F : D} {a : Q ⟶ P} {b : P ⟶ N}
    {f : M ⟶ N} {π : N ⟶ T} {p : F ⟶ M} [Epi p] {l : F ⟶ P} [HasBinaryCoproduct Q F]
    (hab : a ≫ b = 0) (hb : IsColimit (CokernelCofork.ofπ b hab))
    (hfπ : f ≫ π = 0) (hπ : IsColimit (CokernelCofork.ofπ π hfπ))
    (hl : l ≫ b = p ≫ f) :
    IsColimit (CokernelCofork.ofπ (b ≫ π)
      (coprod_desc_comp_comp_eq_zero hab hfπ hl)) := by
  have hbepi : Epi b := Cofork.IsColimit.epi hb
  have hπepi : Epi π := Cofork.IsColimit.epi hπ
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {A} k hk ↦ ?_
  have ha : a ≫ k = 0 := by
    have h := coprod.inl ≫= hk
    rwa [coprod.inl_desc_assoc, comp_zero] at h
  have hlk : l ≫ k = 0 := by
    have h := coprod.inr ≫= hk
    rwa [coprod.inr_desc_assoc, comp_zero] at h
  obtain ⟨k₁, hk₁⟩ := CokernelCofork.IsColimit.desc' hb k ha
  have hk₁' : b ≫ k₁ = k := hk₁
  have hfk₁ : f ≫ k₁ = 0 := by
    rw [← cancel_epi p, ← Category.assoc, ← hl, Category.assoc, hk₁', hlk, comp_zero]
  obtain ⟨k₂, hk₂⟩ := CokernelCofork.IsColimit.desc' hπ k₁ hfk₁
  have hk₂' : π ≫ k₂ = k₁ := hk₂
  exact ⟨k₂, by rw [Category.assoc, hk₂', hk₁']⟩

end CategoryTheory.Limits

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}

/-- A binary coproduct of two coproducts of copies of one object `O` is a coproduct of copies of
`O` indexed by the sum of the two index types. -/
noncomputable def isColimitCofanSumOfBinaryCofan {K I : Type t} {O P₁ P₂ : SheafOfModules.{m} R}
    {ι₁ : K → (O ⟶ P₁)} {ι₂ : I → (O ⟶ P₂)}
    (h₁ : IsColimit (Cofan.mk P₁ ι₁)) (h₂ : IsColimit (Cofan.mk P₂ ι₂))
    {bc : BinaryCofan P₁ P₂} (h : IsColimit bc) :
    IsColimit (Cofan.mk (f := fun _ : K ⊕ I ↦ O) bc.pt
      (Sum.elim (fun k ↦ ι₁ k ≫ bc.inl) (fun i ↦ ι₂ i ≫ bc.inr))) := by
  refine Cofan.IsColimit.mk _
    (fun s ↦ BinaryCofan.IsColimit.desc h
      (Cofan.IsColimit.desc h₁ fun k ↦ s.inj (.inl k))
      (Cofan.IsColimit.desc h₂ fun i ↦ s.inj (.inr i)))
    (fun s j ↦ ?_) (fun s n hn ↦ ?_)
  · cases j with
    | inl k =>
      change (ι₁ k ≫ bc.inl) ≫ _ = _
      rw [Category.assoc, BinaryCofan.IsColimit.inl_desc]
      simpa using Cofan.IsColimit.fac h₁ (fun k ↦ s.inj (.inl k)) k
    | inr i =>
      change (ι₂ i ≫ bc.inr) ≫ _ = _
      rw [Category.assoc, BinaryCofan.IsColimit.inr_desc]
      simpa using Cofan.IsColimit.fac h₂ (fun i ↦ s.inj (.inr i)) i
  · refine BinaryCofan.IsColimit.hom_ext h ?_ ?_
    · refine Cofan.IsColimit.hom_ext h₁ _ _ fun k ↦ ?_
      have hk : (ι₁ k ≫ bc.inl) ≫ n = s.inj (.inl k) := hn (.inl k)
      change ι₁ k ≫ bc.inl ≫ n = ι₁ k ≫ _
      rw [← Category.assoc, hk, BinaryCofan.IsColimit.inl_desc]
      exact (Cofan.IsColimit.fac h₁ (fun k ↦ s.inj (.inl k)) k).symm
    · refine Cofan.IsColimit.hom_ext h₂ _ _ fun i ↦ ?_
      have hi : (ι₂ i ≫ bc.inr) ≫ n = s.inj (.inr i) := hn (.inr i)
      change ι₂ i ≫ bc.inr ≫ n = ι₂ i ≫ _
      rw [← Category.assoc, hi, BinaryCofan.IsColimit.inr_desc]
      exact (Cofan.IsColimit.fac h₂ (fun i ↦ s.inj (.inr i)) i).symm

/-- A module with a global presentation is the target of an epimorphism from a coproduct of
copies of the structure sheaf: the presenting cokernel map is such an epimorphism. -/
theorem HasGlobalPresentation.exists_epi_of_isColimit_cofan {M : SheafOfModules.{m} R}
    (hM : HasGlobalPresentation M) :
    ∃ (I : Type (max u v r m)) (F : SheafOfModules.{max u v r m} R)
      (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ F),
      Nonempty (IsColimit (Cofan.mk F ι)) ∧
        ∃ p : F ⟶ uliftForPresentation.{u, v, r, m, max u v r} M, Epi p := by
  obtain ⟨I, _, P, _, ι, _, hP, _, _, b, _, ⟨hb⟩⟩ := hM
  exact ⟨I, P, ι, hP, b, Cofork.IsColimit.epi hb⟩

/-- Let `T` be the cokernel of `f : M ⟶ N`, also after the lift to the larger universe, let `N` have
a presentation `Q ⟶ P ⟶ N` and let `p : F ⟶ M` be an epimorphism from a coproduct of copies of the
structure sheaf. If `p ≫ f` lifts to `F ⟶ P`, then `T` has a global presentation. -/
theorem HasGlobalPresentation.of_isColimit_cokernelCofork_of_lift
    {M N T : SheafOfModules.{m} R} {f : M ⟶ N} {π : N ⟶ T}
    {I K I' : Type (max u v r m)} {P Q F : SheafOfModules.{max u v r m} R}
    {ι : ∀ _ : I,
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ P}
    {κ : ∀ _ : K,
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ Q}
    {ν : ∀ _ : I',
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ F}
    (hP : IsColimit (Cofan.mk P ι)) (hQ : IsColimit (Cofan.mk Q κ))
    (hF : IsColimit (Cofan.mk F ν)) [HasBinaryCoproduct Q F]
    {a : Q ⟶ P} {b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} N}
    (hab : a ≫ b = 0) (hb : IsColimit (CokernelCofork.ofπ b hab))
    {p : F ⟶ uliftForPresentation.{u, v, r, m, max u v r} M} [Epi p] {l : F ⟶ P}
    (hl : l ≫ b = p ≫ uliftForPresentationMap.{u, v, r, m, max u v r} f)
    (hfπ : uliftForPresentationMap.{u, v, r, m, max u v r} f ≫
      uliftForPresentationMap.{u, v, r, m, max u v r} π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ
      (uliftForPresentationMap.{u, v, r, m, max u v r} π) hfπ)) :
    HasGlobalPresentation T :=
  ⟨I, K ⊕ I', P, Q ⨿ F, ι,
    Sum.elim (fun k ↦ κ k ≫ coprod.inl) (fun i ↦ ν i ≫ coprod.inr), ⟨hP⟩,
    ⟨isColimitCofanSumOfBinaryCofan hQ hF
      (bc := BinaryCofan.mk coprod.inl coprod.inr) (coprodIsCoprod Q F)⟩,
    coprod.desc a l, b ≫ uliftForPresentationMap.{u, v, r, m, max u v r} π,
    coprod_desc_comp_comp_eq_zero hab hfπ hl,
    ⟨isColimitCokernelCoforkCompOfLift hab hb hfπ hπ hl⟩⟩

end SheafOfModules

end
