/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/MorphismExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Mathlib.Algebra.Category.ModuleCat.AB
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentExtension.ArtinReesSeparation
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Support
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension

/-!
# Extension of a morphism of coherent modules from an open subscheme

Let `X` be a Noetherian scheme, `F` a coherent and `G` a quasi-coherent module, and `φ : F|_U ⟶
G|_U` a morphism over an open subscheme `U`.  There are a coherent submodule `F' ⊆ F` with `F'|_U =
F|_U` and a morphism `F' ⟶ G` which extends `φ`.

## Main results

* `AlgebraicGeometry.exists_coherent_submodule_extension_of_isNoetherian`: this statement.
* `AlgebraicGeometry.exists_coherent_submodule_of_isIso_restrict`: a morphism of coherent modules `K
  ⟶ F` which is an isomorphism over `U` is a monomorphism on a coherent submodule of `K` which
  agrees with `K` over `U`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01Y9](https://stacks.math.columbia.edu/tag/01Y9)
* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Algebraization (kernelSubmodule kernelSubmodule_toSubmodule_obj
  kernelSubmodule_obj_affine kernelSubmoduleIso idealKernel_isQuasicoherent
  mem_submodule_of_affine)
open DCAG.AlgebraicGeometry.IdealPowerSmul
open DCAG.AlgebraicGeometry.IntegralReduction (isIso_restrictFunctor_map_of_forall_app
  isIso_app_of_isIso_restrictFunctor_map)

universe u

namespace AlgebraicGeometry

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Monomorphisms detected on sections -/

/-- A morphism of modules which is injective on the sections over every open is a monomorphism. -/
lemma mono_of_val_app_injective {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ W : (Opens X)ᵒᵖ, Function.Injective (f.val.app W)) : Mono f :=
  (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    (PresheafOfModules.mono_of_injective (f := f.val) fun {W} => h W)

/-! ### The graph of a morphism over an open subscheme -/

/-- The graph `x ↦ (x, φ x)` of a morphism `φ : F|_U ⟶ G|_U`, as a morphism to the restriction of `F
⊞ G`. -/
noncomputable def graphHom (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    (Scheme.Modules.restrictFunctor U.ι).obj F ⟶
      (Scheme.Modules.restrictFunctor U.ι).obj (F ⊞ G) :=
  (Scheme.Modules.restrictFunctor U.ι).map biprod.inl +
    φ ≫ (Scheme.Modules.restrictFunctor U.ι).map biprod.inr

/-- The graph of `φ` followed by the first projection is the identity. -/
lemma graphHom_comp_fst (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    graphHom F G U φ ≫ (Scheme.Modules.restrictFunctor U.ι).map biprod.fst = 𝟙 _ := by
  simp [graphHom, Preadditive.add_comp, Category.assoc, ← Functor.map_comp]

/-- The graph of `φ` followed by the second projection is `φ`. -/
lemma graphHom_comp_snd (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    graphHom F G U φ ≫ (Scheme.Modules.restrictFunctor U.ι).map biprod.snd = φ := by
  simp [graphHom, Preadditive.add_comp, Category.assoc, ← Functor.map_comp]

/-- The graph of `φ` is a monomorphism. -/
instance mono_graphHom (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) : Mono (graphHom F G U φ) :=
  mono_of_mono_fac (graphHom_comp_fst F G U φ)

/-- The first projection restricted to the graph of `φ` is an isomorphism. -/
lemma isIso_graphSubobject_arrow_comp_fst (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    IsIso ((Subobject.mk (graphHom F G U φ)).arrow ≫
      (Scheme.Modules.restrictFunctor U.ι).map biprod.fst) := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk (graphHom F G U φ)]
  simp only [Category.assoc, graphHom_comp_fst, Category.comp_id]
  infer_instance

/-- The second projection restricted to the graph of `φ` is the first one followed by `φ`. -/
lemma graphSubobject_arrow_comp_snd (F G : X.Modules) (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    (Subobject.mk (graphHom F G U φ)).arrow ≫
        (Scheme.Modules.restrictFunctor U.ι).map biprod.fst ≫ φ =
      (Subobject.mk (graphHom F G U φ)).arrow ≫
        (Scheme.Modules.restrictFunctor U.ι).map biprod.snd := by
  have h1 : graphHom F G U φ ≫
      (Scheme.Modules.restrictFunctor U.ι).map biprod.fst ≫ φ = φ := by
    rw [← Category.assoc, graphHom_comp_fst, Category.id_comp]
  rw [← Subobject.underlyingIso_hom_comp_eq_mk (graphHom F G U φ)]
  simp only [Category.assoc]
  rw [h1, graphHom_comp_snd]

/-! ### Ideal sheaves vanishing on an open -/

/-- An ideal whose support is disjoint from an affine open is the unit ideal there. -/
private lemma ideal_eq_top_of_notMem_support (J : X.IdealSheafData) (W : X.affineOpens)
    (hW : ∀ x ∈ (W.1 : Set X), x ∉ (J.support : Set X)) : J.ideal W = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  have hempty : X.zeroLocus (U := W.1) (J.ideal W) ∩ (W.1 : Set X) = ∅ := by
    rw [← Scheme.IdealSheafData.coe_support_inter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxW => hW x hxW hx
  have himage := W.2.fromSpec_image_zeroLocus (J.ideal W)
  rw [hempty] at himage
  exact Set.image_eq_empty.mp himage

/-- The ideal of the complement of `U` is the unit ideal on every affine open contained in `U`. -/
lemma closedIdeal_compl_ideal_eq_top (U : X.Opens) (W : X.affineOpens)
    (hWU : W.1 ≤ U) :
    (closedIdeal ⟨(U : Set X)ᶜ, isClosed_compl_iff.mpr U.2⟩).ideal W = ⊤ := by
  refine ideal_eq_top_of_notMem_support _ W fun x hxW hx => ?_
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx
  exact hx (hWU hxW)

/-! ### Sections of a submodule which exhaust the ambient module -/

/-- The inclusion of a submodule which has the same sections over every open contained in `U` is an
isomorphism over `U`. -/
lemma isIso_restrictFunctor_map_submodule_ι {K : X.Modules} (P : K.Submodule)
    (U : X.Opens) (hP : ∀ W : X.Opens, W ≤ U → P.toSubmodule.obj (op W) = ⊤) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map P.ι) :=
  isIso_restrictFunctor_map_of_forall_app P.ι U fun W hW =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun _ _ hab => Subtype.ext hab,
        fun s => ⟨⟨s, (hP W hW).ge Submodule.mem_top⟩, rfl⟩⟩

/-- Over an open on which `ℐ` is the unit ideal, `ℐ ^ n K` and `K` have the same sections. -/
lemma idealPowSmul_obj_eq_top (J : X.IdealSheafData) (n : ℕ) (K : X.Modules)
    [K.IsQuasicoherent] (U : X.Opens)
    (hJ : ∀ W : X.affineOpens, W.1 ≤ U → J.ideal W = ⊤) (W : X.Opens) (hWU : W ≤ U) :
    (idealPowSmul J n K).toSubmodule.obj (op W) = ⊤ :=
  localSections_idealPowFamily_eq_top J n K fun V hV => hJ V (hV.trans hWU)

/-! ### The separation argument -/

/-- The kernel of a morphism of modules which is an isomorphism over `U` is supported
in the complement of `U`. -/
private theorem supp_kernelSubmodule_subset_compl {F K : X.Modules}
    (U : X.Opens) (p : K ⟶ F) (hp : IsIso ((Scheme.Modules.restrictFunctor U.ι).map p))
    (hq : (kernelSubmodule p).toSheafOfModules.IsQuasicoherent) :
    SheafOfModules.supp (kernelSubmodule p).toSheafOfModules ⊆ (U : Set X)ᶜ := by
  intro x hx hxU
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
  refine notMem_supp_of_smul_eq_zero K _ hq ⟨V, hV⟩ x hxV 1 (fun h => ?_) (fun m hm => ?_) hx
  · exact (inferInstance : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.IsPrime).ne_top
      ((Ideal.eq_top_iff_one _).2 h)
  · have hker : (kernelSubmodule p).toSubmodule.obj (op V) = ⊥ := by
      rw [kernelSubmodule_toSubmodule_obj, LinearMap.ker_eq_bot]
      exact ((ConcreteCategory.isIso_iff_bijective _).1
        (isIso_app_of_isIso_restrictFunctor_map p U hp V hVU)).1
    have hzero : ∀ y ∈ (kernelSubmodule p).toSubmodule.obj (op V), y = 0 :=
      fun y hy => (Submodule.mem_bot _).1 (hker.le hy)
    rw [one_smul]
    exact hzero m hm

/-- A morphism is a monomorphism on a submodule whose sections over the affine opens intersect the
kernel trivially. -/
private theorem mono_ι_comp_of_inf_eq_bot {F K : X.Modules} (P : K.Submodule) (p : K ⟶ F)
    (h : ∀ V : X.affineOpens, P.toSubmodule.obj (op (V : X.Opens)) ⊓
      (kernelSubmodule p).toSubmodule.obj (op (V : X.Opens)) = ⊥) : Mono (P.ι ≫ p) := by
  refine mono_of_val_app_injective _ fun W a b hab => Subtype.ext (sub_eq_zero.1 ?_)
  have hker : (a.1 - b.1 : K.val.obj W) ∈ (kernelSubmodule p).toSubmodule.obj W := by
    rw [kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hab
  have hbot := mem_submodule_of_affine (⊥ : K.Submodule) W.unop (a.1 - b.1) fun V i =>
    (SheafOfModules.Submodule.bot_obj K (op (V : X.Opens))).ge ((h V).le
      ⟨P.toSubmodule.map_mem i.op (Submodule.sub_mem _ a.2 b.2),
        (kernelSubmodule p).toSubmodule.map_mem i.op hker⟩)
  exact (Submodule.mem_bot _).1 ((SheafOfModules.Submodule.bot_obj K (op W.unop)).le hbot)

/-- Let `p : K ⟶ F` be a morphism of coherent modules on a Noetherian scheme which is an isomorphism
over an open `U`.  There is a coherent submodule `P ⊆ K` with `P|_U = K|_U` on which `p` is a
monomorphism. -/
theorem exists_coherent_submodule_of_isIso_restrict [IsNoetherian X] (F K : X.Modules)
    [F.IsCoherent] [K.IsCoherent] (U : X.Opens) (p : K ⟶ F)
    (hp : IsIso ((Scheme.Modules.restrictFunctor U.ι).map p)) :
    ∃ P : K.Submodule, P.toSheafOfModules.IsCoherent ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map P.ι) ∧ Mono (P.ι ≫ p) := by
  let J := closedIdeal ⟨(U : Set X)ᶜ, isClosed_compl_iff.mpr U.2⟩
  let I := kernelSubmodule (SheafOfModules.unitToPushforwardObjUnit
    J.subschemeι.toRingCatSheafHom)
  have hKqc : K.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent K
  have hFqc : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have hLqc : (kernelSubmodule p).toSheafOfModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (kernelSubmoduleIso p).symm inferInstance
  have hLcoh : (kernelSubmodule p).toSheafOfModules.IsCoherent :=
    isCoherent_of_isQuasicoherent_submodule K _ hLqc
  obtain ⟨n, hn⟩ := (exists_idealPowerMultiple_eq_bot_iff_supp_subset
    (kernelSubmodule p).toSheafOfModules J).2 (by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact supp_kernelSubmodule_subset_compl U p hp hLqc)
  rw [idealPowerMultiple_eq_bot_iff] at hn
  have hJqc : I.toSheafOfModules.IsQuasicoherent := idealKernel_isQuasicoherent _
  obtain ⟨m, hm⟩ := exists_idealPow_smul_inf_eq_bot K (kernelSubmodule p) I n fun V => by
    rw [kernelSubmodule_obj_affine]
    refine le_antisymm (Submodule.smul_le.2 fun a ha s hs => (Submodule.mem_bot _).2 ?_) bot_le
    exact congrArg Subtype.val ((Submodule.eq_bot_iff _).1 (hn V) _
      (Submodule.smul_mem_smul ha (Submodule.mem_top (x := ⟨s, hs⟩))))
  refine ⟨idealPowSmul J m K, isCoherent_idealPowSmul _ m K,
    isIso_restrictFunctor_map_submodule_ι _ U (fun W hW =>
      idealPowSmul_obj_eq_top _ m K U (closedIdeal_compl_ideal_eq_top U) W hW),
    mono_ι_comp_of_inf_eq_bot _ p fun V => ?_⟩
  have h := hm V
  rwa [kernelSubmodule_obj_affine, ← obj_idealPowSmul J m K V] at h

/-! ### The extension -/

/-- Let `F` be a coherent and `G` a quasi-coherent module on a Noetherian scheme.  The graph of a
morphism `φ : F|_U ⟶ G|_U` extends to a coherent module `Q` with morphisms to `F` and `G`. -/
private theorem exists_coherent_graph_extension [IsNoetherian X]
    (F G : X.Modules) [F.IsCoherent] [G.IsQuasicoherent] (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    ∃ (Q : X.Modules) (_ : Q.IsCoherent) (f : Q ⟶ F) (g : Q ⟶ G),
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) ∧
        (Scheme.Modules.restrictFunctor U.ι).map f ≫ φ =
          (Scheme.Modules.restrictFunctor U.ι).map g := by
  have hFqc : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have hqs : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ => NoetherianSpace.isCompact _⟩
  have hRF : ((Scheme.Modules.restrictFunctor U.ι).obj F).IsCoherent :=
    AlgebraicGeometry.Modules.isCoherent_restrict F U
  let Γ := Subobject.mk (graphHom F G U φ)
  have hgqc : (Γ : U.toScheme.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso (graphHom F G U φ)).symm
        (SheafOfModules.isQuasicoherent_of_isCoherent _)
  have hgft : (Γ : U.toScheme.Modules).IsFiniteType :=
    isFiniteType_of_iso_modules (Subobject.underlyingIso (graphHom F G U φ))
      _root_.SheafOfModules.IsCoherent.isFiniteType
  obtain ⟨Q, hQqc, hQft, eQ, heQ⟩ :=
    exists_finiteTypeQuasicoherentSubobject_extension (F ⊞ G) U (NoetherianSpace.isCompact _) Γ
  have hQqc' : (Q : X.Modules).IsQuasicoherent := hQqc
  have hQft' : (Q : X.Modules).IsFiniteType := hQft
  have hfst : (Scheme.Modules.restrictFunctor U.ι).map (Q.arrow ≫ biprod.fst) =
      eQ.hom ≫ Γ.arrow ≫ (Scheme.Modules.restrictFunctor U.ι).map biprod.fst := by
    rw [Functor.map_comp, heQ, Category.assoc]
  refine ⟨Q, DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
    (F := (Q : X.Modules)), Q.arrow ≫ biprod.fst, Q.arrow ≫ biprod.snd, ?_, ?_⟩
  · rw [hfst]
    exact IsIso.comp_isIso' inferInstance (isIso_graphSubobject_arrow_comp_fst F G U φ)
  · rw [hfst, Functor.map_comp, heQ, Category.assoc, Category.assoc, Category.assoc,
      graphSubobject_arrow_comp_snd]

/-- Let `F` be a coherent and `G` a quasi-coherent module on a Noetherian scheme and `φ : F|_U ⟶
G|_U` a morphism over an open subscheme `U`.  There are a coherent submodule `F' ⊆ F` with `F'|_U =
F|_U` and a morphism `F' ⟶ G` which extends `φ`. -/
theorem exists_coherent_submodule_extension_of_isNoetherian [IsNoetherian X]
    (F G : X.Modules) [F.IsCoherent] [G.IsQuasicoherent] (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    ∃ (F' : X.Modules) (_ : F'.IsCoherent) (i : F' ⟶ F) (_ : Mono i)
      (φ' : F' ⟶ G) (e : F'.restrict U.ι ≅ F.restrict U.ι),
      (Scheme.Modules.restrictFunctor U.ι).map i = e.hom ∧
        e.hom ≫ φ = (Scheme.Modules.restrictFunctor U.ι).map φ' := by
  obtain ⟨Q, hQ, f, g, hf, hfg⟩ := exists_coherent_graph_extension F G U φ
  obtain ⟨P, hPcoh, hPiso, hPmono⟩ := exists_coherent_submodule_of_isIso_restrict F Q U f hf
  have hmap := Functor.map_comp (Scheme.Modules.restrictFunctor U.ι) P.ι f
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (P.ι ≫ f)) := by
    rw [hmap]
    exact IsIso.comp_isIso' hPiso hf
  refine ⟨P.toSheafOfModules, hPcoh, P.ι ≫ f, hPmono, P.ι ≫ g,
    asIso ((Scheme.Modules.restrictFunctor U.ι).map (P.ι ≫ f)), rfl, ?_⟩
  rw [asIso_hom, hmap, Category.assoc, hfg]
  exact (Functor.map_comp (Scheme.Modules.restrictFunctor U.ι) P.ι g).symm

end AlgebraicGeometry

end
