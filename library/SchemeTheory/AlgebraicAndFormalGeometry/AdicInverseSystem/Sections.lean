/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent

/-!
# Sections of `I ^ n M` on affine opens

## Main results

* `DCAG.Algebraization.surjective_app_of_epi_of_isAffineOpen`: an epimorphism of quasi-coherent
  modules is surjective on sections over affine opens.
* `DCAG.Algebraization.idealPowerMultiple_toSubmodule_obj_affine`: `(I ^ n M)(U) = I(U) ^ n M(U)`
  for a quasi-coherent module `M` and an affine open `U`.

## References

* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf
  sectionsModuleRingCatSheaf

/-- The isomorphism `Γ(X, U) ≅ Γ(X, U')` of the pullback along `Spec Γ(X, U) ⟶ X` with image `U' =
U` is the identity. -/
theorem fromSpec_appIso_inv_apply {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (h : U = hU.fromSpec ''ᵁ ⊤) (a : Γ(X, U)) :
    X.presheaf.map (eqToHom h).op ((hU.fromSpec.appIso ⊤).inv
      ((Scheme.ΓSpecIso Γ(X, U)).inv a)) = a := by
  have hle : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤) :=
    fun x _ ↦ ⟨x, trivial, rfl⟩
  have h₁ : hU.fromSpec.appLE U ⊤ (by simp) = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  have h₂ : X.presheaf.map (eqToHom h).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv =
      (hU.fromSpec.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', ← h₁]
    exact hU.fromSpec.map_appLE' (U := hU.fromSpec ''ᵁ ⊤) (U' := U) (V := ⊤) hle h
  have h₃ : X.presheaf.map (eqToHom h).op =
      (hU.fromSpec.appIso ⊤).hom ≫ (Scheme.ΓSpecIso Γ(X, U)).hom := by
    rw [← h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [h₃, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

/-- The sections of `M` on an affine open `U` are the global sections of its restriction to `Spec
Γ(X, U)`. -/
noncomputable def affineSectionsEquiv {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Γ(M.restrict hU.fromSpec, ⊤) ≃ₗ[Γ(X, U)] Γ(M, U) := by
  let f := hU.fromSpec
  have hImage : U = f ''ᵁ ⊤ := by rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let eTopAb : Γ(M.restrict f, ⊤) ≅ Γ(M, U) :=
    M.restrictAppIso f ⊤ ≪≫ M.presheaf.mapIso (eqToIso hImage).op
  let eTop0 : Γ(M.restrict f, ⊤) ≃+ Γ(M, U) := eTopAb.addCommGroupIsoToAddEquiv
  have htop (a : Γ(X, U)) (m' : Γ(M.restrict f, ⊤)) :
      eTop0 (a • m') = a • eTop0 m' := by
    change eTopAb.hom (a • m') = a • eTopAb.hom m'
    rw [Scheme.Modules.smul_Spec_def]
    have hres : (Spec Γ(X, U)).presheaf.map (⊤ : (Spec Γ(X, U)).Opens).leTop.op = 𝟙 _ := rfl
    simp only [hres, CategoryTheory.id_apply, eTopAb, Iso.trans_hom, ConcreteCategory.comp_apply,
      Scheme.Modules.smul_restrictAppIso_hom_apply, Functor.mapIso_hom, Iso.op_hom, M.map_smul]
    congr 1
    exact fromSpec_appIso_inv_apply U hU hImage a
  exact
    show Γ(M.restrict f, ⊤) ≃ₗ[Γ(X, U)] Γ(M, U) from { eTop0 with map_smul' := htop }

/-- An inclusion of submodules of a sheaf of modules is local on affine opens. -/
lemma submodule_le_of_affine {X : Scheme.{u}} {M : X.Modules}
    (P Q : M.Submodule)
    (h : ∀ U : X.affineOpens,
      P.toSubmodule.obj (op U.1) ≤ Q.toSubmodule.obj (op U.1)) : P ≤ Q := by
  refine SheafOfModules.Submodule.le_iff.mpr (PresheafOfModules.Submodule.le_iff.mpr ?_)
  intro U s hs
  exact mem_submodule_of_affine Q U.unop s fun V i ↦ h V (P.toSubmodule.map i.op hs)

/-- Two submodules are equal if they are isomorphic over the sheaf of modules. -/
lemma submodule_eq_of_iso {X : Scheme.{u}} {M : X.Modules}
    (P Q : M.Submodule) (e : P.toSheafOfModules ≅ Q.toSheafOfModules)
    (hcomp : e.hom ≫ Q.ι = P.ι) : P = Q := by
  have key : ∀ (R S : M.Submodule) (d : R.toSheafOfModules ≅ S.toSheafOfModules),
      d.hom ≫ S.ι = R.ι → R ≤ S := by
    intro R S d hd
    refine submodule_le_of_affine R S fun U x hx ↦ ?_
    have hz : ((d.hom.val.app (op U.1)).hom ⟨x, hx⟩).val = x :=
      congrArg (fun k : R.toSheafOfModules ⟶ M ↦ (k.val.app (op U.1)).hom ⟨x, hx⟩) hd
    exact hz ▸ ((d.hom.val.app (op U.1)).hom ⟨x, hx⟩).property
  exact le_antisymm (key P Q e hcomp) (key Q P e.symm (e.inv_comp_eq.mpr hcomp.symm))

/-- An epimorphism of quasi-coherent modules is surjective on sections over affine opens. -/
lemma surjective_app_of_epi_of_isAffineOpen {X : Scheme.{u}}
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] (U : X.affineOpens) :
    Function.Surjective (f.app U.1) := by
  let g := U.2.fromSpec
  have : IsOpenImmersion g := U.2.isOpenImmersion_fromSpec
  let f' := (Scheme.Modules.restrictFunctor g).map f
  let P := SheafOfModules.isQuasicoherent
    (Spec (CommRingCat.of Γ(X, U))).ringCatSheaf
  let M' : P.FullSubcategory := ⟨M.restrict g, by infer_instance⟩
  let N' : P.FullSubcategory := ⟨N.restrict g, by infer_instance⟩
  let f'' : M' ⟶ N' := ObjectProperty.homMk f'
  have hf'' : Epi f'' := by
    constructor
    intro Z a b hab
    apply ObjectProperty.hom_ext _
    exact (cancel_epi f').mp (congrArg (fun k ↦ k.hom) hab)
  let E := AlgebraicGeometry.tildeEquiv (R := CommRingCat.of Γ(X, U))
  have hEpiΓ : Epi (E.inverse.map f'') := Functor.map_epi E.inverse f''
  have hs : Function.Surjective (f'.app ⊤) := by
    have h := (ModuleCat.epi_iff_surjective _).mp hEpiΓ
    exact h
  have hnat : f'.app ⊤ ≫ (N.restrictAppIso g ⊤).hom =
      (M.restrictAppIso g ⊤).hom ≫ f.app (g ''ᵁ ⊤) := by
    ext x
    rfl
  have hU : g ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  rw [← hU]
  intro y
  obtain ⟨x, hx⟩ := hs ((N.restrictAppIso g ⊤).inv y)
  exact ⟨(M.restrictAppIso g ⊤).hom x, (congrArg (fun k ↦ k x) hnat).symm.trans
    ((congrArg (N.restrictAppIso g ⊤).hom hx).trans (Iso.inv_hom_id_apply _ y))⟩

/-- The morphism of sheaves of `modulesSpecToSheaf` on sections. -/
private lemma modulesSpecToSheaf_map_apply {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (g : M ⟶ N) (W : (Spec R).Opens) (x : Γ(M, W)) :
    ((modulesSpecToSheaf.map g).hom.app (op W)) x = g.app W x := rfl

/-- The functor of global sections on an affine scheme, on elements. -/
private lemma moduleSpecΓFunctor_map_apply {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (g : M ⟶ N) (x : Γ(M, ⊤)) :
    (moduleSpecΓFunctor (R := R)).map g x = g.app ⊤ x := rfl

/-- A function that annihilates the global sections of a quasi-coherent module on an affine scheme
annihilates all sections. -/
private lemma smul_eq_zero_of_forall_top {R : CommRingCat.{u}}
    (T : (Spec R).Modules) [T.IsQuasicoherent] (r : R)
    (h : ∀ x : Γ(T, ⊤), r • x = 0) (V : (Spec R).Opens) (x : Γ(T, V)) :
    r • x = 0 := by
  let a' : modulesSpecToSheaf.obj T ⟶ modulesSpecToSheaf.obj T :=
    ⟨{ app := fun W ↦ ConcreteCategory.ofHom (C := ModuleCat R)
         (X := (modulesSpecToSheaf.obj T).obj.obj W)
         (Y := (modulesSpecToSheaf.obj T).obj.obj W)
         (LinearMap.lsmul R Γ(T, W.unop) r)
       naturality := by
         intro W Z i
         ext y
         exact (((modulesSpecToSheaf.obj T).obj.map i).hom.map_smul r y).symm }⟩
  let a : T ⟶ T := SpecModulesToSheafFullyFaithful.preimage a'
  have haapp (W : (Spec R).Opens) (x : Γ(T, W)) : a.app W x = r • x := by
    have hh := congrArg (fun k ↦ (k.hom.app (op W)) x)
      (SpecModulesToSheafFullyFaithful.map_preimage a')
    simp only [modulesSpecToSheaf_map_apply, a'] at hh
    convert hh using 1
    rfl
  let T' : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
    ⟨T, inferInstance⟩
  have ha : a = 0 := by
    have he : (tildeEquiv (R := R)).inverse.map (ObjectProperty.homMk a : T' ⟶ T') =
        (tildeEquiv (R := R)).inverse.map (ObjectProperty.homMk 0 : T' ⟶ T') := by
      apply ModuleCat.hom_ext
      ext y
      change (a.app ⊤).hom y = ((0 : T ⟶ T).app ⊤).hom y
      have h0 : ((0 : T ⟶ T).app ⊤) y = 0 := rfl
      exact ((haapp ⊤ y).trans (h y)).trans h0.symm
    exact congrArg (fun k ↦ k.hom) ((tildeEquiv (R := R)).inverse.map_injective he)
  have hh := congrArg (fun k ↦ (k.app V).hom x) ha
  simpa only [haapp, Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply] using hh

/-- Restriction of functions commutes with the pullback along `Spec Γ(X, U) ⟶ X`. -/
private lemma fromSpec_map_app {X : Scheme.{u}} (U : X.affineOpens)
    {W : X.Opens} (hWU : W ≤ U.1) (r : Γ(X, U)) :
    (U.2.fromSpec.app W) (X.presheaf.map (homOfLE hWU).op r) =
      (Spec Γ(X, U)).presheaf.map (U.2.fromSpec ⁻¹ᵁ W).leTop.op
        ((Scheme.ΓSpecIso Γ(X, U)).inv r) := by
  have h := U.2.fromSpec.naturality (homOfLE hWU).op
  rw [U.2.fromSpec_app_self] at h
  have hh := congrArg (fun k ↦ k r) h
  simp only [Category.assoc, ← Functor.map_comp, ConcreteCategory.comp_apply] at hh
  convert hh using 2

/-- Let `T` be a quasi-coherent module on `Spec Γ(X, U)` that `I(U)` annihilates, and `W ⊆ U` an
affine open. Then `I(W)` annihilates the sections on `W` of its direct image. -/
private lemma pushforward_annihilated_of_le {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (T : (Spec Γ(X, U)).Modules) [T.IsQuasicoherent]
    (hT : ∀ r ∈ I.ideal U, ∀ x : Γ(T, ⊤), r • x = 0) (W : X.affineOpens) (hWU : W ≤ U)
    (s : Γ(X, W)) (hs : s ∈ I.ideal W)
    (y : Γ((Scheme.Modules.pushforward U.2.fromSpec).obj T, W)) : s • y = 0 := by
  let f := U.2.fromSpec
  let H := (Scheme.Modules.pushforward f).obj T
  have key (s : Γ(X, W)) (hs : s ∈ I.ideal W) (y : Γ(H, W)) : s • y = 0 := by
    rw [← I.map_ideal hWU] at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨a, ha, rfl⟩ := hs
      change Γ(T, f ⁻¹ᵁ W.1) at y
      change (f.app W.1) (X.presheaf.map (homOfLE hWU).op a) • y = 0
      dsimp only [f] at y ⊢
      exact (congrArg (fun b : Γ(Spec Γ(X, U), f ⁻¹ᵁ W.1) ↦ b • y)
        (fromSpec_map_app U hWU a)).trans
        (smul_eq_zero_of_forall_top T a (hT a ha) (f ⁻¹ᵁ W.1) y)
    | zero => exact zero_smul _ _
    | add a b ha hb h₁ h₂ => rw [add_smul, h₁, h₂, add_zero]
    | smul a b hb h => rw [smul_eq_mul, mul_smul, h, smul_zero]
  exact key s hs y

/-- Let `T` be a quasi-coherent module on `Spec Γ(X, U)` that `I(U)` annihilates. Then `I`
annihilates its direct image on `X`. -/
private lemma pushforward_annihilated {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (T : (Spec Γ(X, U)).Modules) [T.IsQuasicoherent]
    (hT : ∀ r ∈ I.ideal U, ∀ x : Γ(T, ⊤), r • x = 0)
    (V : X.affineOpens) (r : Γ(X, V)) (hr : r ∈ I.ideal V)
    (x : Γ((Scheme.Modules.pushforward U.2.fromSpec).obj T, V)) : r • x = 0 := by
  let f := U.2.fromSpec
  have : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  let H := (Scheme.Modules.pushforward f).obj T
  have key (W : X.affineOpens) (hWU : W ≤ U) (s : Γ(X, W)) (hs : s ∈ I.ideal W) (y : Γ(H, W)) :
      s • y = 0 := pushforward_annihilated_of_le I U T hT W hWU s hs y
  change @SMul.smul Γ(Spec Γ(X, U), f ⁻¹ᵁ V.1) Γ(T, f ⁻¹ᵁ V.1) inferInstance
    (f.app V.1 r) x = 0
  refine TopCat.Presheaf.IsSheaf.section_ext T.isSheaf fun z hz ↦ ?_
  have hzU : f z ∈ U.1 := by
    have : f z ∈ f.opensRange := ⟨z, rfl⟩
    simpa only [f, U.2.opensRange_fromSpec] using this
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show f z ∈ V.1 ⊓ U.1 from ⟨hz, hzU⟩)
      (V.1 ⊓ U.1).2
  let W' : X.affineOpens := ⟨W, hW⟩
  have hWV' : W ≤ V.1 := le_trans hWV inf_le_left
  refine ⟨f ⁻¹ᵁ W, (Opens.map f.base).monotone hWV', hzW, ?_⟩
  change H.presheaf.map (homOfLE hWV').op (r • x) = H.presheaf.map (homOfLE hWV').op 0
  rw [H.map_smul, map_zero]
  have hWU : W ≤ U.1 := le_trans hWV inf_le_right
  exact key W' hWU (X.presheaf.map (homOfLE hWV').op r)
    (I.ideal_le_comap_ideal hWV' hr) _

/-- `affineSectionsEquiv` is natural in the sheaf of modules. -/
lemma affineSectionsEquiv_naturality {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) [IsOpenImmersion hU.fromSpec]
    (x : Γ(M.restrict hU.fromSpec, ⊤)) :
    affineSectionsEquiv N U hU (((Scheme.Modules.restrictFunctor hU.fromSpec).map g).app ⊤ x) =
      g.app U (affineSectionsEquiv M U hU x) := by
  let i : op (hU.fromSpec ''ᵁ ⊤) ⟶ op U :=
    (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by
      rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec])).op
  change N.presheaf.map i (g.app _ x) = g.app _ (M.presheaf.map i x)
  exact (congrArg (fun k ↦ k x) (g.mapPresheaf.naturality i)).symm

/-- Let `F` be a quasi-coherent module on `Spec R` and `K` a submodule of its global sections. Then
there is a morphism to a quasi-coherent module whose map on global sections is surjective with
kernel `K`. -/
private lemma exists_quotient_Spec {R : CommRingCat.{u}} (F : (Spec R).Modules)
    [F.IsQuasicoherent] (K : Submodule R Γ(F, ⊤)) :
    ∃ (T : (Spec R).Modules) (_ : T.IsQuasicoherent) (q : F ⟶ T),
      Function.Surjective (q.app ⊤) ∧ ∀ x, q.app ⊤ x = 0 ↔ x ∈ K := by
  let G := moduleSpecΓFunctor (R := R)
  let adj := tilde.adjunction (R := R)
  let B : ModuleCat R := ModuleCat.of R (Γ(F, ⊤) ⧸ K)
  let p : G.obj F ⟶ B := ConcreteCategory.ofHom (C := ModuleCat R) (X := G.obj F) (Y := B) K.mkQ
  have : IsIso (adj.counit.app F) := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  let e := asIso (adj.counit.app F)
  let q : F ⟶ (tilde.functor R).obj B := e.inv ≫ (tilde.functor R).map p
  have he : G.map e.inv = adj.unit.app (G.obj F) := by
    refine (cancel_mono (G.map e.hom)).1 ?_
    rw [← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
    exact (adj.right_triangle_components F).symm
  have hq : G.map q = p ≫ adj.unit.app B := (Functor.map_comp _ _ _).trans
    ((congrArg (fun g ↦ g ≫ G.map ((tilde.functor R).map p)) he).trans (adj.unit.naturality p).symm)
  have : IsIso (adj.unit.app B) := inferInstanceAs (IsIso (tilde.toOpen B ⊤))
  have hu := ConcreteCategory.bijective_of_isIso (adj.unit.app B)
  have hq' (x : Γ(F, ⊤)) : q.app ⊤ x = adj.unit.app B (K.mkQ x) :=
    (moduleSpecΓFunctor_map_apply q x).symm.trans (congrArg (fun k ↦ (ConcreteCategory.hom k) x) hq)
  refine ⟨_, inferInstance, q, fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hu.2 y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective b
    exact ⟨x, hq' x⟩
  · rw [hq', ← Submodule.Quotient.mk_eq_zero K]
    exact map_eq_zero_iff _ hu.1

/-- Let `T` be a quasi-coherent module on `Spec Γ(X, U)` that `I(U) ^ n` annihilates. Then every
morphism from the restriction of `M` to `T` vanishes on `I ^ n M`. -/
private lemma restrict_idealPowerMultiple_comp_eq_zero {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) (U : X.affineOpens) [IsOpenImmersion U.2.fromSpec]
    (T : (Spec Γ(X, U)).Modules) [T.IsQuasicoherent]
    (hT : ∀ r ∈ (I ^ n).ideal U, ∀ x : Γ(T, ⊤), r • x = 0) (q : M.restrict U.2.fromSpec ⟶ T) :
    (Scheme.Modules.restrictFunctor U.2.fromSpec).map
      ((idealPowerMultiple I n M).ι : (idealPowerMultiple I n M).toSheafOfModules ⟶ M) ≫ q = 0 := by
  let P := idealPowerMultiple I n M
  let P' : X.Modules := P.toSheafOfModules
  let Pι : P' ⟶ M := P.ι
  let adj := Scheme.Modules.restrictAdjunction U.2.fromSpec
  let q' : M ⟶ (Scheme.Modules.pushforward U.2.fromSpec).obj T := (adj.homEquiv M T) q
  have hPQ : P ≤ kernelSubmodule q' := by
    refine (idealPowerMultiple_le_iff I n M _).mpr fun V ↦ Submodule.smul_le.mpr fun r hr w _ ↦ ?_
    rw [kernelSubmodule_toSubmodule_obj]
    change q'.app V.1 (r • w) = 0
    rw [Scheme.Modules.Hom.app_smul]
    exact pushforward_annihilated (I ^ n) U T hT V r hr _
  have hz : Pι ≫ q' = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
    ext x
    have hx := hPQ (op V) x.property
    rw [kernelSubmodule_toSubmodule_obj] at hx
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app]
    exact hx
  refine (adj.homEquiv P' T).injective ((adj.homEquiv_naturality_left Pι q).trans ?_)
  rw [hz, Adjunction.homEquiv_unit]
  simp

/-- For a quasi-coherent module `M` and an affine open `U`, `(I ^ n M)(U) = I(U) ^ n M(U)`. -/
lemma idealPowerMultiple_toSubmodule_obj_affine {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    (idealPowerMultiple I n M).toSubmodule.obj (op U.1) =
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  let P := idealPowerMultiple I n M
  refine le_antisymm (fun x hx ↦ ?_) ((idealPowerMultiple_le_iff I n M P).mp le_rfl U)
  let f := U.2.fromSpec
  have : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  have : (M.restrict f).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  let K : Submodule Γ(X, U) Γ(M.restrict f, ⊤) := (I ^ n).ideal U • ⊤
  obtain ⟨T, _, q, hq, hK⟩ := exists_quotient_Spec (M.restrict f) K
  have hT : ∀ r ∈ (I ^ n).ideal U, ∀ x : Γ(T, ⊤), r • x = 0 := fun r hr x ↦ by
    obtain ⟨y, rfl⟩ := hq x
    exact (((moduleSpecΓFunctor (R := Γ(X, U))).map q).hom.map_smul r y).symm.trans
      ((hK _).2 (Submodule.smul_mem_smul hr Submodule.mem_top))
  have hz := restrict_idealPowerMultiple_comp_eq_zero I n M U T hT q
  let P' : X.Modules := P.toSheafOfModules
  let Pι : P' ⟶ M := P.ι
  let z := (affineSectionsEquiv P' U.1 U.2).symm ⟨x, hx⟩
  let y := ((Scheme.Modules.restrictFunctor f).map Pι).app ⊤ z
  have hy : y ∈ K := (hK y).1 (congrArg (fun k ↦ k.app ⊤ z) hz)
  have heval : affineSectionsEquiv M U.1 U.2 y = x := by
    rw [affineSectionsEquiv_naturality (U := U.1) (hU := U.2)]
    exact congrArg (Pι.app U.1) (LinearEquiv.apply_symm_apply _ _)
  rw [← heval]
  exact Submodule.smul_top_le_comap_smul_top ((I ^ n).ideal U)
    (affineSectionsEquiv M U.1 U.2).toLinearMap hy

end DCAG.Algebraization

end
