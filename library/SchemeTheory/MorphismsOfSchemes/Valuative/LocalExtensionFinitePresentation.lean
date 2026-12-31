/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Valuative/LocalExtensionFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extending a homomorphism of local rings to an open neighbourhood

## Main results

* `AlgebraicGeometry.exists_open_morphism_inducing_localHom_of_locallyOfFinitePresentation`: let `Y`
  be locally of finite presentation over `S`. A local homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` over `S`
  comes from a morphism over `S` on an open neighbourhood of `x`.

## References

* [Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry


/-- The sections of `X` over the open neighbourhoods of `x`, with the germs as maps to the local
ring at `x`. -/
private noncomputable def germCocone (X : Scheme.{u}) (x : X) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ X.presheaf) where
  pt := X.presheaf.stalk x
  ι.app i := X.presheaf.germ ((OpenNhds.inclusion x).obj i.unop) x i.unop.2
  ι.naturality i j f := by
    simpa using X.presheaf.germ_res ((OpenNhds.inclusion x).map f.unop) x j.unop.2

/-- The local ring at `x` is the colimit of the sections over the open neighbourhoods of `x`. -/
private noncomputable def germCoconeIsColimit (X : Scheme.{u}) (x : X) :
    Limits.IsColimit (germCocone X x) :=
  .ofIsoColimit (Limits.colimit.isColimit _) (Limits.Cocone.ext (Iso.refl _))

/-- A homomorphism to `𝒪_{X,x}` from an algebra of finite presentation over a ring that maps to
`Γ(X, 𝒪_X)` factors through the sections over an open neighbourhood of `x`. -/
private lemma exists_germ_comp_of_finitePresentation
    {X : Scheme.{u}} {x : X} {R A : CommRingCat.{u}}
    (φ : A →+* X.presheaf.stalk x) (φRA : R →+* A) (φRX : R →+* Γ(X, ⊤))
    (hfp : φRA.FinitePresentation)
    (e : φ.comp φRA = (X.presheaf.germ ⊤ x trivial).hom.comp φRX) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (ψ : A →+* Γ(X, U)),
      φ = (X.presheaf.germ U x hxU).hom.comp ψ ∧
      ψ.comp φRA = (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp φRX := by
  let D := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let d (i : (OpenNhds x)ᵒᵖ) : Opposite.op (⊤ : OpenNhds x) ⟶ i :=
    Opposite.op (homOfLE (show i.unop ≤ (⊤ : OpenNhds x) from le_top))
  let α : (Functor.const (OpenNhds x)ᵒᵖ).obj R ⟶ D :=
    { app i := CommRingCat.ofHom φRX ≫ D.map (d i)
      naturality i j f := (Category.id_comp _).trans <|
        (congrArg (CommRingCat.ofHom φRX ≫ ·) (D.map_comp (d i) f)).trans
          (Category.assoc _ _ _).symm }
  have hcompat (i : (OpenNhds x)ᵒᵖ) :
      CommRingCat.ofHom φRA ≫ CommRingCat.ofHom φ = α.app i ≫ (germCocone X x).ι.app i := by
    refine (CommRingCat.hom_ext e).trans ?_
    exact (congrArg (CommRingCat.ofHom φRX ≫ ·) ((germCocone X x).w (d i))).symm
  obtain ⟨i, ψ, hψ, hφ⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit (R := R)
    (F := D) (α := α) (f := CommRingCat.ofHom φRA) (c := germCocone X x)
    (hc := germCoconeIsColimit X x) hfp (CommRingCat.ofHom φ) hcompat
  exact ⟨i.unop.1, i.unop.2, ψ.hom, congrArg CommRingCat.Hom.hom hφ,
    congrArg CommRingCat.Hom.hom hψ⟩

/-- The neighbourhood in `exists_germ_comp_of_finitePresentation` can be taken affine. -/
private lemma exists_lift_of_finitePresentation
    {X : Scheme.{u}} {x : X} {R A : CommRingCat.{u}}
    (φ : A →+* X.presheaf.stalk x) (φRA : R →+* A) (φRX : R →+* Γ(X, ⊤))
    (hfp : φRA.FinitePresentation)
    (e : φ.comp φRA = (X.presheaf.germ ⊤ x trivial).hom.comp φRX) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (φ' : A →+* Γ(X, V)),
      φ = (X.presheaf.germ V x hxV).hom.comp φ' ∧
      (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom.comp φRX =
        φ'.comp φRA ∧ IsAffineOpen V := by
  obtain ⟨V₀, hxV₀, ψ, h₁, h₂⟩ := exists_germ_comp_of_finitePresentation φ φRA φRX hfp e
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, iVV₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV₀ V₀.2
  refine ⟨V, hxV, (X.presheaf.map (homOfLE iVV₀).op).hom.comp ψ, ?_, ?_, hV⟩
  · calc
      φ = (X.presheaf.germ V₀ x hxV₀).hom.comp ψ := h₁
      _ = (X.presheaf.map (homOfLE iVV₀).op ≫ X.presheaf.germ V x hxV).hom.comp ψ :=
        congrArg (fun k => k.comp ψ)
          (congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE iVV₀) x hxV)).symm
      _ = (X.presheaf.germ V x hxV).hom.comp
          ((X.presheaf.map (homOfLE iVV₀).op).hom.comp ψ) := by
        simp only [CommRingCat.hom_comp, RingHom.comp_assoc]
  · have hmapcomp : (X.presheaf.map (homOfLE iVV₀).op).hom.comp
          (X.presheaf.map (homOfLE (show V₀ ≤ ⊤ from le_top)).op).hom =
          (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom := by
      rw [← CommRingCat.hom_comp, ← X.presheaf.map_comp (homOfLE _).op (homOfLE iVV₀).op]; rfl
    rw [← hmapcomp, RingHom.comp_assoc, RingHom.comp_assoc, h₂]

/-- If a ring map `χ : Γ(Y, V) → Γ(Z, W)` induces the map `θ` of local rings, the morphism `W ⟶ Y`
given by `χ` induces `θ`. -/
private lemma fromSpecStalk_comp_of_SpecMap_germ_eq {Y Z : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) {y : Y} (hyV : y ∈ V) {z : Z} {W : Z.Opens} (hzW : z ∈ W)
    (χ : Γ(Y, V) ⟶ Γ(Z, W)) (θ : Y.presheaf.stalk y ⟶ Z.presheaf.stalk z)
    (hSpecRing : Spec.map θ ≫ Spec.map (Y.presheaf.germ V y hyV) =
      Spec.map (Z.presheaf.germ W z hzW) ≫ Spec.map χ) :
    Spec.map θ ≫ Y.fromSpecStalk y =
      W.fromSpecStalkOfMem z hzW ≫ (W.toSpecΓ ≫ Spec.map χ ≫ hV.fromSpec) := by
  calc
    _ = Spec.map θ ≫ hV.fromSpecStalk hyV := by
      rw [hV.fromSpecStalk_eq_fromSpecStalk]
    _ = Spec.map θ ≫ Spec.map (Y.presheaf.germ V y hyV) ≫ hV.fromSpec := by
      simp [IsAffineOpen.fromSpecStalk]
    _ = Spec.map (Z.presheaf.germ W z hzW) ≫ Spec.map χ ≫ hV.fromSpec :=
      congrArg (· ≫ hV.fromSpec) hSpecRing
    _ = _ := by rw [← W.fromSpecStalkOfMem_toSpecΓ_assoc z hzW]

/-- Taking germs at a point of an open `U` is compatible with the isomorphism of the local rings of
`X` and of the open subscheme `U`. -/
lemma Scheme.Opens.germ_comp_stalkIso_inv_eq_appLE {X : Scheme.{u}} (U : X.Opens) {x : X}
    (hx : x ∈ U) (eU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    X.presheaf.germ U x hx ≫ (U.stalkIso ⟨x, hx⟩).inv =
      U.ι.appLE U ⊤ eU ≫ U.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial := by
  calc
    _ = X.presheaf.germ U x hx ≫ U.ι.stalkMap ⟨x, hx⟩ := by rw [U.stalkIso_inv]
    _ = U.ι.app U ≫ U.toScheme.presheaf.germ (U.ι ⁻¹ᵁ U) ⟨x, hx⟩ hx := by
      simpa using Scheme.Hom.germ_stalkMap U.ι U ⟨x, hx⟩ hx
    _ = _ := by
      simpa only [Scheme.Hom.appLE, Category.assoc] using
        (congrArg (U.ι.app U ≫ ·)
          (U.toScheme.presheaf.germ_res (homOfLE eU) ⟨x, hx⟩ trivial)).symm

/-- The isomorphism of the local rings of `X` and of an open subscheme `U` is compatible with the
morphisms from their spectra to `X`. -/
lemma Scheme.Opens.SpecMap_stalkIso_hom_fromSpecStalk_ι {X : Scheme.{u}} (U : X.Opens) (x : U) :
    Spec.map (U.stalkIso x).hom ≫ U.toScheme.fromSpecStalk x ≫ U.ι =
      X.fromSpecStalk (U.ι x) := by
  have hcomp : U.ι.stalkMap x ≫ (U.stalkIso x).hom = 𝟙 _ := by
    rw [← U.stalkIso_inv]
    exact (U.stalkIso x).inv_hom_id
  have hcancel : Spec.map (U.stalkIso x).hom ≫ Spec.map (U.ι.stalkMap x) = 𝟙 _ := by
    rw [← Spec.map_comp, hcomp]
    simp
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk (f := U.ι) (x := x), ← Category.assoc, hcancel]
  simp

/-- Let `X` and `Y` be schemes over `S`, with affine opens `W` and `V` over an affine open `T` of
`S`. The morphism `W ⟶ Y` given by a homomorphism `Γ(Y, V) → Γ(X, W)` of `Γ(S, T)`-algebras is a
morphism over `S`. -/
lemma toSpecΓ_SpecMap_fromSpec_comp_of_appLE_eq {S X Y : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    {T : S.Opens} (hT : IsAffineOpen T) {V : Y.Opens} (hV : IsAffineOpen V) (hVT : V ≤ q ⁻¹ᵁ T)
    {W : X.Opens} (hW : IsAffineOpen W) (hWT : W ≤ p ⁻¹ᵁ T) (ψ : Γ(Y, V) ⟶ Γ(X, W))
    (h : p.appLE T W hWT = q.appLE T V hVT ≫ ψ) :
    W.toSpecΓ ≫ Spec.map ψ ≫ hV.fromSpec ≫ q = W.ι ≫ p := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec q hT hV hVT, ← Spec.map_comp_assoc, ← h,
    IsAffineOpen.SpecMap_appLE_fromSpec p hT hW hWT, ← Category.assoc, hW.toSpecΓ_fromSpec]

/-- A homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` over `S` is compatible with the pullbacks of the sections of
`𝒪_S` over an open `T`. -/
lemma appLE_germ_comp_eq_app_germ {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S) {x : X} {y : Y}
    (e : pX x = pY y) (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
    (hφ : pY.stalkMap y ≫ φ =
      S.presheaf.stalkSpecializes (Inseparable.of_eq e).specializes ≫ pX.stalkMap x)
    {T : S.Opens} (hxT : pX x ∈ T) {V : Y.Opens} (hyV : y ∈ V) (hVT : V ≤ pY ⁻¹ᵁ T) :
    pY.appLE T V hVT ≫ Y.presheaf.germ V y hyV ≫ φ =
      pX.app T ≫ X.presheaf.germ (pX ⁻¹ᵁ T) x hxT := by
  have hyT : pY y ∈ T := hVT hyV
  rw [Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res_assoc]
  calc
    _ = S.presheaf.germ T (pY y) hyT ≫ pY.stalkMap y ≫ φ := by
      simpa only [Category.assoc] using (Scheme.Hom.germ_stalkMap_assoc pY T y hyT φ).symm
    _ = _ := by
      rw [hφ, TopCat.Presheaf.germ_stalkSpecializes_assoc]
      exact Scheme.Hom.germ_stalkMap pX T x hxT

/-- The statement of `appLE_germ_comp_eq_app_germ` with `X` replaced by the preimage of `T`. -/
lemma appLE_germ_comp_stalkIso_inv_eq_appLE_germ {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    {x : X} {y : Y} (e : pX x = pY y) (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
    (hφ : pY.stalkMap y ≫ φ =
      S.presheaf.stalkSpecializes (Inseparable.of_eq e).specializes ≫ pX.stalkMap x)
    {T : S.Opens} (hxT : pX x ∈ T) {V : Y.Opens} (hyV : y ∈ V) (hVT : V ≤ pY ⁻¹ᵁ T) :
    pY.appLE T V hVT ≫ Y.presheaf.germ V y hyV ≫ φ ≫ ((pX ⁻¹ᵁ T).stalkIso ⟨x, hxT⟩).inv =
      ((pX ⁻¹ᵁ T).ι ≫ pX).appLE T ⊤ (fun z _ ↦ z.2) ≫
        (pX ⁻¹ᵁ T).toScheme.presheaf.germ ⊤ ⟨x, hxT⟩ trivial := by
  calc
    _ = (pY.appLE T V hVT ≫ Y.presheaf.germ V y hyV ≫ φ) ≫
        ((pX ⁻¹ᵁ T).stalkIso ⟨x, hxT⟩).inv := by
      simp only [Category.assoc]
    _ = _ := by
      rw [appLE_germ_comp_eq_app_germ pX pY e φ hφ hxT hyV hVT, pX.app_eq_appLE, Category.assoc,
        Scheme.Opens.germ_comp_stalkIso_inv_eq_appLE (pX ⁻¹ᵁ T) hxT (fun z _ ↦ z.2),
        ← Category.assoc]
      exact congrArg (· ≫ _)
        (Scheme.Hom.appLE_comp_appLE (pX ⁻¹ᵁ T).ι pX T (pX ⁻¹ᵁ T) ⊤ le_rfl _)

/-- Let `W` be an open of an open subscheme `U` of `X`. If a morphism on `W` induces a map of local
rings at `x`, so does the corresponding morphism on the image of `W` in `X`. -/
lemma SpecMap_fromSpecStalk_eq_isoImage_inv_comp {X Y : Scheme.{u}} {U : X.Opens} {x : U}
    {W : U.toScheme.Opens} (hxW : x ∈ W) (hxU : x.1 ∈ U.ι ''ᵁ W) {y : Y}
    (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x.1) (f : W.toScheme ⟶ Y)
    (h : Spec.map (φ ≫ (U.stalkIso x).inv) ≫ Y.fromSpecStalk y =
      W.fromSpecStalkOfMem x hxW ≫ f) :
    Spec.map φ ≫ Y.fromSpecStalk y =
      (U.ι ''ᵁ W).fromSpecStalkOfMem x.1 hxU ≫ (U.ι.isoImage W).inv ≫ f := by
  have hfrom : Spec.map (U.stalkIso x).hom ≫ W.fromSpecStalkOfMem x hxW ≫
      (U.ι.isoImage W).hom = (U.ι ''ᵁ W).fromSpecStalkOfMem x.1 hxU := by
    apply (cancel_mono (U.ι ''ᵁ W).ι).mp
    calc
      _ = Spec.map (U.stalkIso x).hom ≫ W.fromSpecStalkOfMem x hxW ≫
          ((U.ι.isoImage W).hom ≫ (U.ι ''ᵁ W).ι) := by simp [Category.assoc]
      _ = Spec.map (U.stalkIso x).hom ≫ (W.fromSpecStalkOfMem x hxW ≫ W.ι) ≫ U.ι := by
        rw [Scheme.Hom.isoImage_hom_ι, Category.assoc]
      _ = X.fromSpecStalk x.1 := by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι W x hxW]
        exact Scheme.Opens.SpecMap_stalkIso_hom_fromSpecStalk_ι U x
      _ = _ := (Scheme.Opens.fromSpecStalkOfMem_ι _ _ hxU).symm
  have hspecMap : Spec.map φ =
      Spec.map (U.stalkIso x).hom ≫ Spec.map (φ ≫ (U.stalkIso x).inv) := by
    rw [← Spec.map_comp]
    congr 1
    simp
  have hfrom' : Spec.map (U.stalkIso x).hom ≫ W.fromSpecStalkOfMem x hxW =
      (U.ι ''ᵁ W).fromSpecStalkOfMem x.1 hxU ≫ (U.ι.isoImage W).inv := by
    rw [← hfrom]
    simp
  rw [hspecMap, Category.assoc, h, ← Category.assoc, hfrom', Category.assoc]

/-- Let `x` be a point of a scheme `X` over an affine open `T` of `S`, and `V` an affine open
neighbourhood of `y` in `Y` over `T`, with `Y` locally of finite presentation over `S`. A
homomorphism `𝒪_{Y,y} ⟶ 𝒪_{X,x}` over `Γ(S, T)` is induced by a morphism over `S` from an open
neighbourhood of `x` to `Y`. -/
private lemma exists_hom_opens_of_appLE_germ_comp_eq {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    [LocallyOfFinitePresentation pY] {x : X} {y : Y} (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
    {T : S.Opens} (hT : IsAffineOpen T) {V : Y.Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)
    (hVT : V ≤ pY ⁻¹ᵁ T) (hXT : ⊤ ≤ pX ⁻¹ᵁ T)
    (h : pY.appLE T V hVT ≫ Y.presheaf.germ V y hyV ≫ φ =
      pX.appLE T ⊤ hXT ≫ X.presheaf.germ ⊤ x trivial) :
    ∃ (W : X.Opens) (hxW : x ∈ W) (f : W.toScheme ⟶ Y), f ≫ pY = W.ι ≫ pX ∧
      Spec.map φ ≫ Y.fromSpecStalk y = W.fromSpecStalkOfMem x hxW ≫ f := by
  obtain ⟨W, hxW, ψ, h₁, h₂, hW⟩ := exists_lift_of_finitePresentation
    (φ.hom.comp (Y.presheaf.germ V y hyV).hom) (pY.appLE T V hVT).hom (pX.appLE T ⊤ hXT).hom
    (pY.finitePresentation_appLE hT hV hVT)
    (by simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom h)
  have hWT : W ≤ pX ⁻¹ᵁ T := le_top.trans hXT
  have hbaseW : pX.appLE T W hWT = pY.appLE T V hVT ≫ CommRingCat.ofHom ψ := by
    rw [← pX.appLE_map hXT (homOfLE (show W ≤ ⊤ from le_top)).op]
    exact CommRingCat.hom_ext h₂
  refine ⟨W, hxW, W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, ?_,
    fromSpecStalk_comp_of_SpecMap_germ_eq hV hyV hxW (CommRingCat.ofHom ψ) φ ?_⟩
  · simp only [Category.assoc]
    exact toSpecΓ_SpecMap_fromSpec_comp_of_appLE_eq pX pY hT hV hVT hW hWT _ hbaseW
  · exact (Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext h₁)).trans (Spec.map_comp _ _))

/-- **Stacks 0BX6, for morphisms locally of finite presentation.** Let `X` and `Y` be schemes over
`S` with `Y` locally of finite presentation, and `x` and `y` points over the same point of `S`. A
local homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` of `𝒪_{S,s}`-algebras is induced by a morphism over `S` from
an open neighbourhood of `x` to `Y` that sends `x` to `y`. -/
@[stacks 0BX6 "local_extension", ega "I 6.5.1" "(ii)"]
public lemma exists_open_morphism_inducing_localHom_of_locallyOfFinitePresentation
    {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    (s : S) (x : X) (y : Y) (hx : pX x = s) (hy : pY y = s)
    (phi : Y.presheaf.stalk y →+* X.presheaf.stalk x)
    (hphi : IsLocalHom phi)
    (hphiS : phi.comp
        ((pY.stalkMap y).hom.comp
          (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm).hom) =
      (pX.stalkMap x).hom.comp
        (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm).hom)
    (hfin : LocallyOfFinitePresentation pY) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (f : (U : Scheme.{u}) ⟶ Y)
      (_hf : f ≫ pY = U.ι ≫ pX)
      (hfy : f ⟨x, hxU⟩ = y),
      ((U.stalkIso ⟨x, hxU⟩).hom.hom.comp
          ((f.stalkMap ⟨x, hxU⟩).hom.comp
            (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hfy).symm).hom)) = phi := by
  have e : pX x = pY y := hx.trans hy.symm
  let φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom phi
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  have hxT : pX x ∈ T := by rwa [hx]
  have hyT : pY y ∈ T := by rwa [hy]
  obtain ⟨_, ⟨V : Y.Opens, hVaff : IsAffineOpen V, rfl⟩, hyV, iVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyT (pY ⁻¹ᵁ T).2
  let U₀ : X.Opens := pX ⁻¹ᵁ T
  let x₀ : U₀ := ⟨x, hxT⟩
  have iVU' : V ≤ pY ⁻¹ᵁ T := fun _ hz ↦ iVU hz
  obtain ⟨W, hxW, f₀, hf₀, hspec₀⟩ := exists_hom_opens_of_appLE_germ_comp_eq (U₀.ι ≫ pX) pY
    (φ ≫ (U₀.stalkIso x₀).inv) hT hVaff hyV iVU' (fun z _ ↦ z.2)
    (appLE_germ_comp_stalkIso_inv_eq_appLE_germ pX pY e φ
      (stalkMap_comp_eq_stalkSpecializes_comp_stalkMap pX pY x y hx hy phi hphiS) hxT hyV iVU')
  have hxU : x ∈ U₀.ι ''ᵁ W := ⟨x₀, hxW, rfl⟩
  have hf : ((U₀.ι.isoImage W).inv ≫ f₀) ≫ pY = (U₀.ι ''ᵁ W).ι ≫ pX := by
    rw [Category.assoc, hf₀]
    simp
  exact ⟨_, hxU, _, hf, stalkMap_eq_of_specMap_comp_fromSpecStalk_eq φ hphi hxU _
    (SpecMap_fromSpecStalk_eq_isoImage_inv_comp hxW hxU φ f₀ hspec₀)⟩

end AlgebraicGeometry
