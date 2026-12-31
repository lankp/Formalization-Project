/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/HigherRankIrreducibleCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on submodules and on
direct images of ideals; two nonzero ideals compared in one statement.
-/
module

public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPushforwardCriterion

/-!
# Direct images of ideals of integral closed subschemes

Let `i : Z ⟶ X` be a closed immersion of an integral scheme into a Noetherian scheme.  The direct
images `i_* I` of the quasi-coherent ideals `I ⊆ 𝒪_Z` are the pieces of the dévissage of coherent
modules.  They are coherent, a nonzero one is supported on all of `i(Z)`, and any two nonzero ones
agree at the generic point of `Z` with a common submodule.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_inf`: the intersection of two coherent
  submodules of a coherent module is coherent.
* `DCAG.AlgebraicGeometry.CoherentDevissage.supp_pushforward_ideal`: the support of the direct image
  of a nonzero ideal.
* `DCAG.AlgebraicGeometry.CoherentDevissage.exists_ideal_mono_isIso_stalk`: the common submodule of
  two nonzero ideals.
* `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_supp_subset`: a property of coherent modules
  that is stable under extensions and holds for the zero module and for the direct images of the
  ideals of the integral closed subschemes in a set `T` holds for all coherent modules supported in
  `T` ([Stacks, Tag 01YG]).

## References

* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
* [Stacks Project, Tag 01YL](https://stacks.math.columbia.edu/tag/01YL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Algebraization (submoduleInclusion submoduleInclusion_comp_ι)
open _root_.AlgebraicGeometry.ClosedImmersionCoherentImage
  (isCoherent_ideal isCoherent_pushforward_ideal)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules.Hom
attribute [local instance_reducible] TopCat.Sheaf

variable {X Z : Scheme.{u}}

/-- A coproduct of zero objects is a zero object. -/
theorem isZero_coproduct {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*} (F : ι → C)
    [HasCoproduct F] (hF : ∀ j, IsZero (F j)) : IsZero (∐ F) :=
  (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun j => (hF j).eq_of_src _ _)

/-! ### Submodules -/

/-- Morphisms of modules on a scheme which agree on all sections are equal. -/
theorem hom_ext_apply {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ U s, (f.val.app U).hom s = (g.val.app U).hom s) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.Hom.ext
  funext U
  apply ModuleCat.Hom.ext
  ext s
  exact h U s

/-- A monomorphism of modules is, up to an isomorphism of its source, the inclusion of a submodule.
-/
theorem exists_submodule_iso_of_mono {F G : X.Modules} (f : F ⟶ G) [Mono f] :
    ∃ H : G.Submodule, Nonempty (F ≅ H.toSheafOfModules) :=
  ⟨_, ⟨IsLimit.conePointUniqueUpToIso
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)) (kernelIsKernel (cokernel.π f)) ≪≫
      (DCAG.Algebraization.kernelSubmoduleIso (cokernel.π f)).symm⟩⟩

/-- The inclusion of one submodule into a larger one is a monomorphism. -/
theorem mono_submoduleInclusion {M : X.Modules} {H K : M.Submodule} (h : H ≤ K) :
    Mono (submoduleInclusion h) :=
  have : Mono H.ι := SheafOfModules.Submodule.instMonoι H
  mono_of_mono_fac (submoduleInclusion_comp_ι h)

/-- The factorization through a submodule `H` of a morphism whose values on sections lie in `H`. -/
noncomputable def submoduleLift {M N : X.Modules} (f : M ⟶ N) (H : N.Submodule)
    (h : ∀ U s, (f.val.app U).hom s ∈ H.toSubmodule.obj U) : M ⟶ H.toSheafOfModules :=
  ⟨{ app := fun U => ModuleCat.ofHom ((f.val.app U).hom.codRestrict _ (h U))
     naturality := by
       intro U V k
       apply ModuleCat.Hom.ext
       ext s
       apply Subtype.ext
       exact PresheafOfModules.naturality_apply f.val k s }⟩

/-- The composite of `submoduleLift f H h` with the inclusion of `H` is `f`. -/
@[simp]
theorem submoduleLift_comp_ι {M N : X.Modules} (f : M ⟶ N) (H : N.Submodule)
    (h : ∀ U s, (f.val.app U).hom s ∈ H.toSubmodule.obj U) : submoduleLift f H h ≫ H.ι = f :=
  hom_ext_apply fun _ _ => rfl

/-- The intersection of two submodules `H` and `K` of `M` is the kernel of `H ⟶ M / K`. -/
theorem nonempty_inf_iso_kernel {M : X.Modules} (H K : M.Submodule) :
    Nonempty ((H ⊓ K).toSheafOfModules ≅ kernel (C := X.Modules) (H.ι ≫ cokernel.π K.ι)) := by
  have : Mono H.ι := SheafOfModules.Submodule.instMonoι H
  have : Mono K.ι := SheafOfModules.Submodule.instMonoι K
  let a : (H ⊓ K).toSheafOfModules ⟶ H.toSheafOfModules := submoduleInclusion inf_le_left
  let b : (H ⊓ K).toSheafOfModules ⟶ K.toSheafOfModules := submoduleInclusion inf_le_right
  have ha : a ≫ H.ι = b ≫ K.ι := rfl
  have : Mono a := mono_submoduleInclusion _
  have w : a ≫ H.ι ≫ cokernel.π K.ι = 0 := by
    rw [← Category.assoc, ha, Category.assoc, cokernel.condition, comp_zero]
  refine ⟨IsLimit.conePointUniqueUpToIso (KernelFork.IsLimit.ofι' a w fun {A} g hg => ?_)
    (limit.isLimit _)⟩
  have hg' : (g ≫ H.ι) ≫ cokernel.π K.ι = 0 := by rw [Category.assoc, hg]
  let l := Abelian.monoLift K.ι (g ≫ H.ι) hg'
  have hl : l ≫ K.ι = g ≫ H.ι := Abelian.monoLift_comp _ _ hg'
  refine ⟨submoduleLift (g ≫ H.ι) (H ⊓ K) fun U s => ⟨((g.val.app U).hom s).property, ?_⟩,
    hom_ext_apply fun _ _ => rfl⟩
  rw [← hl]
  exact ((l.val.app U).hom s).property

/-- The intersection of two coherent submodules of a coherent module is coherent. -/
@[ega "0 5.3.4" "intersection clause"]
theorem isCoherent_inf {M : X.Modules} (H K : M.Submodule)
    (hH : H.toSheafOfModules.IsCoherent) (hK : K.toSheafOfModules.IsCoherent) (hM : M.IsCoherent) :
    (H ⊓ K).toSheafOfModules.IsCoherent := by
  obtain ⟨e⟩ := nonempty_inf_iso_kernel H K
  have : _root_.SheafOfModules.IsCoherent (kernel (C := X.Modules) (H.ι ≫ cokernel.π K.ι)) :=
    have := DCAG.SheafOfModules.isCoherent_cokernel K.ι
    DCAG.SheafOfModules.isCoherent_kernel _
  exact isCoherent_of_iso e

/-- If the inclusion of `K` in `M` is an isomorphism over `U`, then every section of `M` over an
open subset of `U` lies in `K`. -/
theorem mem_of_isIso_restrict {M : X.Modules} (K : M.Submodule) (U : X.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map K.ι)] (W : (U : Scheme).Opens)
    (s : Γ(M, U.ι ''ᵁ W)) : s ∈ K.toSubmodule.obj (op (U.ι ''ᵁ W)) := by
  let a := Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor U.ι).map K.ι) W
  have ha : IsIso a := by dsimp [a]; infer_instance
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective a).mp inferInstance s
  change t.val = s at ht
  exact ht ▸ t.property

/-- An inclusion of submodules `A ≤ B` is an isomorphism over `U` if every section of `B` over an
open subset of `U` lies in `A`. -/
theorem isIso_restrict_submoduleInclusion {M : X.Modules} {A B : M.Submodule} (h : A ≤ B)
    (U : X.Opens) (hmem : ∀ (W : (U : Scheme).Opens) (s : Γ(B.toSheafOfModules, U.ι ''ᵁ W)),
      s.val ∈ A.toSubmodule.obj (op (U.ι ''ᵁ W))) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (submoduleInclusion h)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  let b := Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor U.ι).map
    (submoduleInclusion h)) W
  have : Mono b := (AddCommGrpCat.mono_iff_injective _).mpr fun s t h =>
    Subtype.ext (congrArg (fun y : Γ(B.toSheafOfModules, U.ι ''ᵁ W) => y.val) h)
  have : Epi b := (AddCommGrpCat.epi_iff_surjective _).mpr fun s => ⟨⟨s.val, hmem W s⟩, rfl⟩
  exact isIso_of_mono_of_epi b

/-! ### Ideals on an integral scheme -/

/-- An ideal with a section which is invertible over an open `V` is the whole structure sheaf over
`V`. -/
theorem isIso_restrict_ι_of_isUnit (H : (SheafOfModules.unit X.ringCatSheaf).Submodule)
    {U V : X.Opens} (hVU : V ≤ U) (t : Γ(X, U)) (ht : t ∈ H.toSubmodule.obj (op U))
    (hu : IsUnit (X.presheaf.map (homOfLE hVU).op t)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map H.ι) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W => ?_
  let W' : X.Opens := V.ι ''ᵁ W
  have hWV : W' ≤ V := by simpa [W'] using V.ι.image_le_opensRange W
  let k : W' ⟶ U := homOfLE (hWV.trans hVU)
  have htH : (X.presheaf.map k.op) t ∈ H.toSubmodule.obj (op W') := H.toSubmodule.map k.op ht
  have htUnit : IsUnit ((X.presheaf.map k.op) t) := by
    have := hu.map (X.presheaf.map (homOfLE hWV).op).hom
    change IsUnit ((X.presheaf.map (homOfLE hWV).op) ((X.presheaf.map (homOfLE hVU).op) t)) at this
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp] at this
  have htop (a : Γ(X, W')) : a ∈ H.toSubmodule.obj (op W') := by
    obtain ⟨v, hv⟩ := htUnit
    have h := (H.toSubmodule.obj (op W')).smul_mem (a * (↑(v⁻¹) : Γ(X, W'))) htH
    change (a * (↑(v⁻¹) : Γ(X, W'))) * ((X.presheaf.map k.op) t) ∈ _ at h
    simpa [← hv, mul_assoc] using h
  have : Mono (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map H.ι) W) :=
    (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  have : Epi (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map H.ι) W) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr fun a => ⟨⟨a, htop a⟩, rfl⟩
  exact isIso_of_mono_of_epi _

/-- A nonzero ideal on an integral scheme is the whole structure sheaf over a neighbourhood of the
generic point. -/
theorem exists_isIso_restrict_ι_of_not_isZero [IsIntegral X]
    (H : (SheafOfModules.unit X.ringCatSheaf).Submodule) (hH : ¬ IsZero H.toSheafOfModules) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso ((Scheme.Modules.restrictFunctor U.ι).map H.ι) := by
  classical
  obtain ⟨U, s, hs⟩ : ∃ (U : X.Opens) (s : Γ(H.toSheafOfModules, U)), (s.val : Γ(X, U)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hH ((IsZero.iff_id_eq_zero _).mpr
      (hom_ext_apply fun U s => Subtype.ext (h U.unop s)))
  let t : Γ(X, U) := s.val
  have hV : (X.basicOpen t : Set X).Nonempty :=
    (X.basicOpen t).ne_bot_iff_nonempty.mp fun h => hs ((basicOpen_eq_bot_iff t).mp h)
  exact ⟨X.basicOpen t,
    ((genericPoint_spec X).mem_open_set_iff (X.basicOpen t).isOpen).mpr (by simpa using hV),
    isIso_restrict_ι_of_isUnit H (X.basicOpen_le t) t s.property
      (X.toRingedSpace.isUnit_res_basicOpen t)⟩

/-- The structure sheaf of a scheme is supported everywhere. -/
theorem mem_supp_unit (x : X) : x ∈ SheafOfModules.supp (SheafOfModules.unit X.ringCatSheaf) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  refine ⟨O.presheaf.germ ⊤ x (by trivial) (1 : Γ(X, ⊤)), fun h => ?_⟩
  obtain ⟨W, hxW, k, l, hW⟩ := O.presheaf.germ_eq x (by trivial) (by trivial)
    (1 : Γ(X, ⊤)) (0 : Γ(X, ⊤)) (h.trans (map_zero _).symm)
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  change (X.presheaf.map k.op) 1 = (X.presheaf.map l.op) 0 at hW
  simp at hW

/-- A nonzero coherent ideal on an integral scheme is supported everywhere. -/
theorem supp_ideal_eq_univ [IsIntegral X] (H : (SheafOfModules.unit X.ringCatSheaf).Submodule)
    (hH : H.toSheafOfModules.IsCoherent) (hne : ¬ IsZero H.toSheafOfModules) :
    SheafOfModules.supp H.toSheafOfModules = Set.univ := by
  have := hH.isFiniteType
  obtain ⟨U, hU, hi⟩ := exists_isIso_restrict_ι_of_not_isZero H hne
  have hst := isIso_stalk_of_isIso_restrict H.ι U (genericPoint X) hU
  have hg : genericPoint X ∈ SheafOfModules.supp H.toSheafOfModules :=
    mem_supp_of_stalk_surjective H.ι _
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance) (mem_supp_unit _)
  exact Set.eq_univ_of_univ_subset
    (((genericPoint_spec X).mem_closed_set_iff
      (SheafOfModules.isClosed_supp H.toSheafOfModules)).mp hg)

/-! ### Direct images along a closed immersion -/

variable (i : Z ⟶ X) [IsClosedImmersion i]

/-- The direct image of a module along a closed immersion is supported in the image. -/
theorem supp_pushforward_subset_range (F : Z.Modules) :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj F) ⊆ Set.range i :=
  (supp_pushforward_of_isClosedImmersion i F).subset.trans (Set.image_subset_range _ _)

/-- If a morphism is an isomorphism on the stalk at `x`, then so is its direct image along a closed
immersion on the stalk at `i x`. -/
theorem isIso_stalk_pushforward_map {F G : Z.Modules} (f : F ⟶ G) (x : Z)
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf f))] :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab (i x)).map
      (Scheme.Modules.Hom.mapPresheaf ((Scheme.Modules.pushforward i).map f))) := by
  let a := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf x
  let b := TopCat.Presheaf.stalkPushforward Ab.{u} i.base G.presheaf x
  have ha : IsIso a := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := Ab.{u}) i.isClosedEmbedding.isInducing F.presheaf x
  have hb : IsIso b := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := Ab.{u}) i.isClosedEmbedding.isInducing G.presheaf x
  let c := (TopCat.Presheaf.stalkFunctor Ab.{u} (i x)).map
    (Scheme.Modules.Hom.mapPresheaf ((Scheme.Modules.pushforward i).map f))
  let d := (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (Scheme.Modules.Hom.mapPresheaf f)
  have hd : IsIso d := inferInstance
  have h : c ≫ b = a ≫ d :=
    (TopCat.Presheaf.stalkPushforward_naturality i.base
      (Scheme.Modules.Hom.mapPresheaf f) x).symm
  have hi : IsIso (c ≫ b) := h ▸ (@IsIso.comp_isIso _ _ _ _ _ a d ha hd)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ c b hb hi

section Noetherian

variable [IsLocallyNoetherian X]

/-- The direct image of a nonzero quasi-coherent ideal of an integral closed subscheme is supported
on the whole subscheme. -/
theorem supp_pushforward_ideal [IsIntegral Z] (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [H.toSheafOfModules.IsQuasicoherent] (hne : ¬ IsZero H.toSheafOfModules) :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) = Set.range i := by
  rw [supp_pushforward_of_isClosedImmersion,
    supp_ideal_eq_univ H (isCoherent_ideal i H) hne, Set.image_univ]

omit [IsLocallyNoetherian X] [IsClosedImmersion i] in
/-- Two nonzero coherent ideals on an integral scheme contain a common coherent ideal which agrees
with both of them at the generic point. -/
theorem exists_ideal_mono_isIso_stalk [IsLocallyNoetherian Z] [IsIntegral Z]
    (A H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hA : A.toSheafOfModules.IsCoherent) (hH : H.toSheafOfModules.IsCoherent)
    (hA₀ : ¬ IsZero A.toSheafOfModules) (hH₀ : ¬ IsZero H.toSheafOfModules) :
    ∃ (B : (SheafOfModules.unit Z.ringCatSheaf).Submodule) (_ : B.toSheafOfModules.IsCoherent)
      (a : (B.toSheafOfModules : Z.Modules) ⟶ A.toSheafOfModules)
      (b : (B.toSheafOfModules : Z.Modules) ⟶ H.toSheafOfModules), Mono a ∧ Mono b ∧
        IsIso ((TopCat.Presheaf.stalkFunctor Ab (genericPoint Z)).map
          (Scheme.Modules.Hom.mapPresheaf a)) ∧
        IsIso ((TopCat.Presheaf.stalkFunctor Ab (genericPoint Z)).map
          (Scheme.Modules.Hom.mapPresheaf b)) := by
  obtain ⟨UA, hUA, hAiso⟩ := exists_isIso_restrict_ι_of_not_isZero A hA₀
  obtain ⟨UH, hUH, hHiso⟩ := exists_isIso_restrict_ι_of_not_isZero H hH₀
  have haU : IsIso ((Scheme.Modules.restrictFunctor UH.ι).map
      (submoduleInclusion (inf_le_left : A ⊓ H ≤ A))) :=
    isIso_restrict_submoduleInclusion _ UH fun W s =>
      ⟨s.property, mem_of_isIso_restrict H UH W s.val⟩
  have hbU : IsIso ((Scheme.Modules.restrictFunctor UA.ι).map
      (submoduleInclusion (inf_le_right : A ⊓ H ≤ H))) :=
    isIso_restrict_submoduleInclusion _ UA fun W s =>
      ⟨mem_of_isIso_restrict A UA W s.val, s.property⟩
  exact ⟨A ⊓ H, isCoherent_inf A H hA hH (CoherenceCriteria.structureSheaf_isCoherent Z),
    submoduleInclusion inf_le_left, submoduleInclusion inf_le_right,
    mono_submoduleInclusion _, mono_submoduleInclusion _,
    isIso_stalk_of_isIso_restrict _ UH _ hUH, isIso_stalk_of_isIso_restrict _ UA _ hUA⟩

end Noetherian

/-! ### Properties stable under extensions -/

section Property

variable (P : X.Modules → Prop)

/-- A property stable under extensions passes from a coherent submodule and the quotient by it to
the module. -/
theorem property_of_mono_of_cokernel
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    {A B : X.Modules} (a : A ⟶ B) [Mono a] (hA : A.IsCoherent) (hB : B.IsCoherent)
    (hPA : P A) (hPC : P (cokernel a)) : P B :=
  hext (ShortComplex.mk a (cokernel.π a) (cokernel.condition a))
    (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact a) inferInstance
      inferInstance) hA hB (DCAG.SheafOfModules.isCoherent_cokernel a) hPA hPC

variable (hzero : P (⊤_ X.Modules))
  (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
    S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)

include hzero hext

omit [IsClosedImmersion i] in
/-- A property which holds for the zero module and is stable under extensions holds for the direct
image of a zero ideal. -/
theorem property_pushforward_of_isZero (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hH : IsZero H.toSheafOfModules) :
    P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) :=
  property_of_iso P hzero hext (isZero_terminal.iso ((Scheme.Modules.pushforward i).map_isZero hH))
    isCoherent_terminal hzero

/-- Let `P` be a property of coherent modules on a Noetherian scheme which holds for the zero module
and is stable under extensions.  If `P` holds for the direct images of the quasi-coherent ideals of
the integral closed subschemes contained in `T`, then `P` holds for all coherent modules supported
in `T`. -/
theorem property_of_supp_subset [IsNoetherian X] (T : Set X)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      Set.range i ⊆ T → ∀ (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
        [H.toSheafOfModules.IsQuasicoherent], ¬ IsZero H.toSheafOfModules →
      P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules))
    (F : X.Modules) (hF : F.IsCoherent) (hFT : SheafOfModules.supp F ⊆ T) : P F := by
  refine (property_of_isCoherent X (fun F => P F ∨ ¬ SheafOfModules.supp F ⊆ T) (Or.inl hzero)
    (fun S hS h1 h2 h3 hP1 hP3 => ?_) (fun i _ _ H hH => ?_) F hF).resolve_right
    (not_not_intro hFT)
  · have : Mono S.f := hS.mono_f
    have : Epi S.g := hS.epi_g
    refine or_iff_not_imp_right.mpr fun hT => ?_
    have hT := not_not.mp hT
    exact hext S hS h1 h2 h3
      (hP1.resolve_right (not_not_intro ((supp_subset_of_mono S.f).trans hT)))
      (hP3.resolve_right (not_not_intro ((supp_subset_of_epi S.g).trans hT)))
  · by_cases hz : IsZero H.toSheafOfModules
    · exact Or.inl (property_pushforward_of_isZero i P hzero hext H hz)
    · refine or_iff_not_imp_right.mpr fun hT => hideal i ?_ H hz
      rw [← supp_pushforward_ideal i H hz]
      exact not_not.mp hT

end Property

end DCAG.AlgebraicGeometry.CoherentDevissage

end
