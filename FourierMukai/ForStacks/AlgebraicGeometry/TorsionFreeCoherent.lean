/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.MeromorphicSectionsStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkEpiMono
import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EtaQuasicoherent
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.DenominatorRule
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TorsionFree
import StacksFrontier.AlgebraicGeometry.Divisors.TorsionFree.Submodule
import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.GenericFreeNeighbourhood
import StacksFrontier.AlgebraicGeometry.MeromorphicGenericPointDecomposition.Globalization

/-!
# A torsion-free coherent module and a free module share a submodule

Let `X` be an integral locally Noetherian scheme and `F` a torsion-free coherent module. Over a
dense open subset `U` the module `F` is free of some rank `r`, and the choice of an isomorphism
`F|_U ≅ 𝒪_U^r` gives an injection of `F` in `𝒦_X^r`. The intersection `G = F ∩ 𝒪_X^r` is a coherent
module with exact sequences `0 → G → F → G₁ → 0` and `0 → G → 𝒪_X^r → G₂ → 0`, and the supports of
`G₁` and `G₂` do not meet `U`: this is [Deb01, proof of Theorem 1.5, (1.1)].

## Main definitions

* `AlgebraicGeometry.overSectionsHom`: the map `F(V) → E(V)`, `V ⊆ U`, of a morphism `F|_U ⟶ E|_U`.
* `AlgebraicGeometry.freeSuccIso`: `𝒪_X^(r+1) ≅ 𝒪_X ⊕ 𝒪_X^r`.

## Main results

* `AlgebraicGeometry.exists_mono_mono_of_over_iso`: two torsion-free coherent modules isomorphic
  over a dense open subset share a coherent submodule that agrees with both over it.
* `AlgebraicGeometry.exists_mono_mono_free_of_isTorsionFree`: the exact sequences (1.1) of [Deb01].

## References

* [Deb01] O. Debarre, *Higher-dimensional algebraic geometry*, proof of Theorem 1.5.
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.GenericPointDecomposition (meromorphicSections)
open Stacks.AlgebraicGeometry.IrreducibleDevissage Stacks.AlgebraicGeometry.ReflexiveModules

noncomputable section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-! ### Modules isomorphic over an open subset -/

section

variable {F E : X.Modules} {U : X.Opens} (e : F.over U ≅ E.over U)

/-- The map `F(V) → E(V)` on sections over `V ⊆ U` of an isomorphism `F|_U ≅ E|_U`. -/
def overSectionsHom {V : X.Opens} (hV : V ≤ U) : Γ(F, V) →+ Γ(E, V) :=
  (e.hom.val.app (op (Over.mk (homOfLE hV)))).hom.toAddMonoidHom

/-- `overSectionsHom` is linear. -/
theorem overSectionsHom_smul {V : X.Opens} (hV : V ≤ U) (r : Γ(X, V)) (x : Γ(F, V)) :
    overSectionsHom e hV (r • x) = r • overSectionsHom e hV x :=
  (e.hom.val.app (op (Over.mk (homOfLE hV)))).hom.map_smul r x

/-- `overSectionsHom` is compatible with restriction. -/
theorem overSectionsHom_map {V V' : X.Opens} (hV : V ≤ U) (i : V' ⟶ V) (x : Γ(F, V)) :
    overSectionsHom e (i.le.trans hV) (F.presheaf.map i.op x) =
      E.presheaf.map i.op (overSectionsHom e hV x) :=
  PresheafOfModules.naturality_apply e.hom.val
    (Over.homMk i : Over.mk (homOfLE (i.le.trans hV)) ⟶ Over.mk (homOfLE hV)).op x

/-- `overSectionsHom` of the inverse isomorphism is the inverse. -/
theorem overSectionsHom_symm {V : X.Opens} (hV : V ≤ U) (x : Γ(F, V)) :
    overSectionsHom e.symm hV (overSectionsHom e hV x) = x :=
  congrArg (fun g ↦ g.val.app (op (Over.mk (homOfLE hV))) x) e.hom_inv_id

/-- An isomorphism over an open set containing the generic point induces a linear map of the stalks
at the generic point. -/
theorem exists_stalkMap_of_over_iso [IsIntegral X] (hU : genericPoint X ∈ U) :
    ∃ φ : F.presheaf.stalk (genericPoint X) →ₗ[X.presheaf.stalk (genericPoint X)]
      E.presheaf.stalk (genericPoint X), ∀ (V : X.Opens) (hV : V ≤ U) (hx : genericPoint X ∈ V)
        (x : Γ(F, V)),
        φ (F.presheaf.germ V _ hx x) = E.presheaf.germ V _ hx (overSectionsHom e hV x) := by
  have hex (t : F.presheaf.stalk (genericPoint X)) : ∃ (V : X.Opens) (_ : V ≤ U)
      (hx : genericPoint X ∈ V) (x : Γ(F, V)), F.presheaf.germ V _ hx x = t := by
    obtain ⟨V, hx, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    exact ⟨V ⊓ U, inf_le_right, ⟨hx, hU⟩, F.presheaf.map (homOfLE inf_le_left).op x,
      F.presheaf.germ_res_apply (homOfLE inf_le_left) _ ⟨hx, hU⟩ x⟩
  have hwd {V V' : X.Opens} (hV : V ≤ U) (hV' : V' ≤ U) (hx : genericPoint X ∈ V)
      (hx' : genericPoint X ∈ V') (x : Γ(F, V)) (x' : Γ(F, V'))
      (h : F.presheaf.germ V _ hx x = F.presheaf.germ V' _ hx' x') :
      E.presheaf.germ V _ hx (overSectionsHom e hV x) =
        E.presheaf.germ V' _ hx' (overSectionsHom e hV' x') := by
    obtain ⟨W, hW, i, i', hii⟩ := TopCat.Presheaf.germ_eq _ _ hx hx' x x' h
    rw [← E.presheaf.germ_res_apply i _ hW, ← E.presheaf.germ_res_apply i' _ hW,
      ← overSectionsHom_map e hV i, ← overSectionsHom_map e hV' i']
    exact congrArg (fun z ↦ E.presheaf.germ W _ hW (overSectionsHom e _ z)) hii
  choose V hV hx x h using hex
  have key (W : X.Opens) (hW : W ≤ U) (hy : genericPoint X ∈ W) (y : Γ(F, W)) :
      E.presheaf.germ _ _ (hx (F.presheaf.germ W _ hy y)) (overSectionsHom e (hV _) (x _)) =
        E.presheaf.germ W _ hy (overSectionsHom e hW y) := hwd _ _ _ _ _ _ (h _)
  refine ⟨{ toFun t := E.presheaf.germ _ _ (hx t) (overSectionsHom e (hV t) (x t)), map_add' := ?_,
            map_smul' := ?_ }, key⟩
  · intro s t
    obtain ⟨V₁, hV₁, h₁, a, rfl⟩ : ∃ (V : X.Opens) (_ : V ≤ U) (hx : genericPoint X ∈ V)
      (x : Γ(F, V)), F.presheaf.germ V _ hx x = s := ⟨_, hV s, hx s, x s, h s⟩
    obtain ⟨V₂, hV₂, h₂, b, rfl⟩ : ∃ (V : X.Opens) (_ : V ≤ U) (hx : genericPoint X ∈ V)
      (x : Γ(F, V)), F.presheaf.germ V _ hx x = t := ⟨_, hV t, hx t, x t, h t⟩
    let i₁ : V₁ ⊓ V₂ ⟶ V₁ := homOfLE inf_le_left
    let i₂ : V₁ ⊓ V₂ ⟶ V₂ := homOfLE inf_le_right
    have hm : genericPoint X ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
    rw [← F.presheaf.germ_res_apply i₁ _ hm, ← F.presheaf.germ_res_apply i₂ _ hm, ← map_add,
      key _ (inf_le_left.trans hV₁), key _ (inf_le_left.trans hV₁),
      key _ (inf_le_left.trans hV₁), map_add, map_add]
  · intro r t
    obtain ⟨V₁, h₁, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ r
    obtain ⟨V₂, hV₂, h₂, b, rfl⟩ : ∃ (V : X.Opens) (_ : V ≤ U) (hx : genericPoint X ∈ V)
      (x : Γ(F, V)), F.presheaf.germ V _ hx x = t := ⟨_, hV t, hx t, x t, h t⟩
    let i₁ : V₁ ⊓ V₂ ⟶ V₁ := homOfLE inf_le_left
    let i₂ : V₁ ⊓ V₂ ⟶ V₂ := homOfLE inf_le_right
    have hm : genericPoint X ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
    rw [← X.presheaf.germ_res_apply i₁ _ hm, ← F.presheaf.germ_res_apply i₂ _ hm]
    have hF := PresheafOfModules.germ_smul (R := X.presheaf) F.val _ _ hm (X.presheaf.map i₁.op r)
      (F.presheaf.map i₂.op b)
    have hE := PresheafOfModules.germ_smul (R := X.presheaf) E.val _ _ hm (X.presheaf.map i₁.op r)
      (overSectionsHom e (inf_le_right.trans hV₂) (F.presheaf.map i₂.op b))
    rw [RingHom.id_apply, key _ (inf_le_right.trans hV₂)]
    refine Eq.trans ?_ hE
    refine (congrArg (fun z ↦ E.presheaf.germ _ _ (hx z) (overSectionsHom e (hV z) (x z)))
      hF.symm).trans ((key _ (inf_le_right.trans hV₂) hm _).trans ?_)
    exact congrArg (E.presheaf.germ _ _ hm) (overSectionsHom_smul e _ _ _)

/-- If a morphism is surjective on the sections over the open subsets of `U`, the support of its
cokernel does not meet `U`. -/
theorem notMem_supp_cokernel_of_surjective_app {M N : X.Modules} (g : M ⟶ N) {x : X} (hx : x ∈ U)
    (h : ∀ V : X.Opens, V ≤ U → Function.Surjective (Scheme.Modules.Hom.app g V)) :
    x ∉ SheafOfModules.supp (cokernel g) := by
  rintro ⟨a, ha⟩
  obtain ⟨b, rfl⟩ := @Stacks.SheafOfModules.StalkEpiMono.stalk_surjective_of_epi _
    X.ringCatSheaf _ _ (cokernel.π g)
    ⟨fun g₁ g₂ hg ↦ (inferInstance : Epi (cokernel.π g)).left_cancellation g₁ g₂ hg⟩ x a
  apply ha
  obtain ⟨V, hxV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ b
  obtain ⟨z, hz⟩ := h (V ⊓ U) inf_le_right (N.presheaf.map (homOfLE inf_le_left).op t)
  change Stacks.ModuleStalk.mapFun (cokernel.π g) x (N.presheaf.germ V x hxV t) = 0
  rw [← N.presheaf.germ_res_apply (homOfLE inf_le_left) x (⟨hxV, hx⟩ : x ∈ V ⊓ U) t, ← hz]
  refine (Stacks.ModuleStalk.mapFun_germ _ x _ _ _).trans ?_
  have hc := congrArg (fun k ↦ Scheme.Modules.Hom.app k (V ⊓ U) z) (cokernel.condition g)
  exact (congrArg _ hc).trans (map_zero _)

end

/-! ### The intersection in the sheaf of meromorphic sections -/

/-- **Two torsion-free coherent modules `F`, `E` on an integral locally Noetherian scheme that are
isomorphic over a dense open subset `U` share a coherent submodule `G`**, and the supports of `F/G`
and `E/G` do not meet `U`. The isomorphism over `U` embeds `F` in the sheaf `𝒦_X(E)` of meromorphic
sections of `E`, and `G = F ∩ E` there. -/
theorem exists_mono_mono_of_over_iso [IsIntegral X] [IsLocallyNoetherian X] {F E : X.Modules}
    {U : X.Opens} [F.IsCoherent] [E.IsCoherent]
    (hF : IsTorsionFree F) (hE : IsTorsionFree E) (e : F.over U ≅ E.over U)
    (hU : genericPoint X ∈ U) :
    ∃ (G : X.Modules) (_ : G.IsCoherent) (i : G ⟶ F) (j : G ⟶ E), Mono i ∧ Mono j ∧
      Disjoint (SheafOfModules.supp (cokernel i)) U ∧
      Disjoint (SheafOfModules.supp (cokernel j)) U := by
  have hFq : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  have hEq : E.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent E
  obtain ⟨φ, hφ⟩ := exists_stalkMap_of_over_iso e hU
  obtain ⟨ψ, hψ⟩ := exists_stalkMap_of_over_iso e.symm hU
  have hinj : Function.Injective φ := by
    refine Function.LeftInverse.injective (g := ψ) fun t ↦ ?_
    obtain ⟨V, hx, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    have hm : genericPoint X ∈ V ⊓ U := ⟨hx, hU⟩
    rw [← F.presheaf.germ_res_apply (homOfLE inf_le_left) _ hm, hφ _ inf_le_right hm,
      hψ _ inf_le_right hm, overSectionsHom_symm]
  let a := homOfStalkMap F E φ
  let b : E ⟶ meromorphicSections X E := toMeromorphicSectionSheafAsModule X E
  have ha : Mono a := mono_homOfStalkMap hF φ hinj
  have hb : Mono b := mono_toMeromorphicSections hE
  have hK : (meromorphicSections X E).IsQuasicoherent :=
    meromorphicSections_isQuasicoherent_of_isReduced X
      (finite_irreducibleComponents_of_isCompact X) E
  have hG : (pullback a b).IsQuasicoherent :=
    Stacks.Divisors.Eta.isQuasicoherent_pullback a b hFq hEq hK
  have hi : Mono (pullback.fst a b) := pullback.fst_of_mono
  have hj : Mono (pullback.snd a b) := pullback.snd_of_mono
  have hab (V : X.Opens) (hV : V ≤ U) (x : Γ(F, V)) :
      Scheme.Modules.Hom.app a V x = Scheme.Modules.Hom.app b V (overSectionsHom e hV x) := by
    by_cases h : genericPoint X ∈ V
    · rw [homOfStalkMap_app _ _ _ _ h, hφ _ hV h]
      exact (toMeromorphicSections_app E V h _).symm
    · have := subsingleton_sections_of_not_generic_mem (meromorphicSections X E) V h
      exact Subsingleton.elim _ _
  have hs (V : X.Opens) (hV : V ≤ U) (x : Γ(F, V)) :
      ∃ d : Γ(pullback a b, V), Scheme.Modules.Hom.app (pullback.fst a b) V d = x :=
    (exists_map_pullback_fst_eq_iff (SheafOfModules.evaluation X.ringCatSheaf (op V)) a b x).2
      ⟨overSectionsHom e hV x, hab V hV x⟩
  refine ⟨pullback a b, ?_, pullback.fst a b, pullback.snd a b, hi, hj,
    Set.disjoint_left.2 fun x hx hxU ↦ notMem_supp_cokernel_of_surjective_app _ hxU hs hx,
    Set.disjoint_left.2 fun x hx hxU ↦ notMem_supp_cokernel_of_surjective_app _ hxU
      (fun V hV y ↦ ?_) hx⟩
  · exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent
      ‹F.IsCoherent› (pullback.fst a b)
  · obtain ⟨d, hd⟩ := hs V hV (overSectionsHom e.symm hV y)
    refine ⟨d, SheafOfModules.app_injective_of_mono hb (op V) ?_⟩
    have hc := congrArg (fun k ↦ Scheme.Modules.Hom.app k V d)
      (pullback.condition (f := a) (g := b))
    refine hc.symm.trans ((congrArg (Scheme.Modules.Hom.app a V) hd).trans ((hab V hV _).trans ?_))
    exact congrArg (Scheme.Modules.Hom.app b V) (overSectionsHom_symm e.symm hV y)

/-! ### Finite free modules -/

/-- `𝒪_X^0` is zero. -/
theorem isZero_free_zero (X : Scheme.{u}) :
    IsZero (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin 0)) : X.Modules) :=
  have h : IsInitial (∐ fun _ : Fin 0 ↦ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
    isColimitEquivIsInitialOfIsEmpty _ _ (colimit.isColimit _)
  ((isZero_zero X.Modules).of_iso (h.uniqueUpToIso (isZero_zero X.Modules).isInitial)).of_iso
    (freeCoproductIso X 0).symm

/-- The coproduct of `r + 1` copies of `O` is `O ⊕ (∐ O)`, with `r` copies on the right. -/
def sigmaFinSuccIso (O : X.Modules) (r : ℕ) :
    (∐ fun _ : Fin (r + 1) ↦ O) ≅ O ⊞ ∐ fun _ : Fin r ↦ O :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (extendCofanIsColimit (fun _ : Fin (r + 1) ↦ O) (coproductIsCoproduct fun _ : Fin r ↦ O)
      (BinaryBiproduct.isColimit O (∐ fun _ : Fin r ↦ O)))

/-- `sigmaFinSuccIso`, for modules `E r` identified with the coproducts of `r` copies of `O`. -/
def biprodIsoOfSigmaIso (O : X.Modules) {E : ℕ → X.Modules}
    (e : ∀ r, (∐ fun _ : Fin r ↦ O) ≅ E r) (r : ℕ) : E (r + 1) ≅ O ⊞ E r :=
  (e (r + 1)).symm ≪≫ sigmaFinSuccIso O r ≪≫ biprod.mapIso (Iso.refl O) (e r)

/-- `𝒪_X^(r+1) ≅ 𝒪_X ⊕ 𝒪_X^r`. -/
def freeSuccIso (X : Scheme.{u}) (r : ℕ) :
    (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin (r + 1))) : X.Modules) ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⊞
        (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r)) : X.Modules) :=
  biprodIsoOfSigmaIso _ (fun r ↦ freeCoproductIso X r) r

/-- Torsion freeness is invariant under isomorphisms. -/
theorem isTorsionFree_of_iso {M N : X.Modules} (e : M ≅ N) (h : IsTorsionFree M) :
    IsTorsionFree N :=
  isTorsionFree_of_injective_app e.inv (fun V ↦ Function.LeftInverse.injective
    (g := Scheme.Modules.Hom.app e.hom V) fun x ↦
      congrArg (fun g ↦ Scheme.Modules.Hom.app g V x) e.inv_hom_id) h

/-- The structure sheaf of an integral scheme is torsion free. -/
theorem isTorsionFree_unit [IsIntegral X] :
    IsTorsionFree (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  have : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  exact (isTorsionFree_iff_forall_isAffineOpen _).2 fun U _ ↦
    (inferInstance : Module.IsTorsionFree Γ(X, U) Γ(X, U))

/-- `𝒪_X^r` is torsion free, for `X` integral. -/
theorem isTorsionFree_free [IsIntegral X] (r : ℕ) :
    IsTorsionFree (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r)) :
      X.Modules) := by
  induction r with
  | zero => exact fun V s _ ↦
      congrArg (fun g ↦ Scheme.Modules.Hom.app g V s) ((isZero_free_zero X).eq_of_src (𝟙 _) 0)
  | succ r ih =>
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let E : X.Modules := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))
    have hO : O.IsQuasicoherent :=
      Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
    have hE : E.IsQuasicoherent := inferInstance
    have : (O ⊞ E).IsQuasicoherent := directSum_isQuasicoherent X.ringCatSheaf O E
    let S : ShortComplex X.Modules := .mk (biprod.inl : O ⟶ O ⊞ E) biprod.snd (by simp)
    have h₁ : S.X₁.IsQuasicoherent := hO
    have h₂ : S.X₂.IsQuasicoherent := this
    have h₃ : S.X₃.IsQuasicoherent := hE
    exact isTorsionFree_of_iso (freeSuccIso X r).symm (isTorsionFree_middle_of_shortExact S
      (ShortComplex.Splitting.ofHasBinaryBiproduct O E).shortExact isTorsionFree_unit ih)

/-! ### Torsion-free coherent modules -/

/-- **[Deb01, proof of Theorem 1.5, (1.1)]**: for a torsion-free coherent module `F` on an integral
locally Noetherian scheme `X` there are a dense open subset `U`, an integer `r` and a coherent
module `G` with monomorphisms `G ⟶ F` and `G ⟶ 𝒪_X^r` whose cokernels have supports that do not
meet `U`.
Here `U` is an open set over which `F` is free of rank `r`, by AxiomMath's
`exists_nonempty_over_iso_free_near_genericPoint` ([Stacks, Tag 0B8J]), and `G = F ∩ 𝒪_X^r` in
`𝒦_X^r` (`exists_mono_mono_of_over_iso`). -/
theorem exists_mono_mono_free_of_isTorsionFree [IsIntegral X] [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (hF : IsTorsionFree F) :
    ∃ (r : ℕ) (G : X.Modules) (_ : G.IsCoherent) (i : G ⟶ F)
      (j : G ⟶ SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))) (U : X.Opens),
      genericPoint X ∈ U ∧ Mono i ∧ Mono j ∧
      Disjoint (SheafOfModules.supp (cokernel i)) U ∧
      Disjoint (SheafOfModules.supp (cokernel j)) U := by
  obtain ⟨r, U, hU, ⟨e⟩⟩ :=
    exists_nonempty_over_iso_free_near_genericPoint F (genericPoint X) (genericPoint_spec X)
  let E : X.Modules := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))
  have : E.IsCoherent := isCoherent_free_ulift r
  let e' : F.over U ≅ E.over U := e ≪≫
    (overIsoOfRestrictIso U _ E (_root_.restrictFunctor_obj_free_iso U.ι _)).symm
  obtain ⟨G, hG, i, j, hi, hj, h₁, h₂⟩ :=
    exists_mono_mono_of_over_iso hF (isTorsionFree_free r) e' hU
  exact ⟨r, G, hG, i, j, U, hU, hi, hj, h₁, h₂⟩

end AlgebraicGeometry
