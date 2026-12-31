/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomEffectiveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FiniteDescentFromAffine
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AffineHomDescentCocycle
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Affine morphisms descend effectively along surjective étale morphisms

Let `f : X ⟶ Y` be a morphism of sheaves on the big fppf site of `S` and `a ⟶ Y` a morphism from an
object of the site. If the base change of `f` to a surjective étale `c ⟶ a` is an affine morphism
of schemes, then so is the base change of `f` to `a`.

## Main results

* `AlgebraicGeometry.Space.exists_iso_pullback_of_descentAction`: a scheme over `a` whose base
  change to `c` is that of `f`, compatibly with the descent datum, is the base change of `f` to
  `a`.
* `AlgebraicGeometry.Space.isAffineHom_presheaf_pullback_snd_of_isPullback`: the statement above
  for affine `a` and `c`.
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isAffineHom`: the statement
  above.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c v o : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a} {w : v ⟶ c}
    {n : o ⟶ a} {t : v ⟶ o} {Fst : yoneda.obj v ⟶ X}
    {P₂ : BigFppfOver B S hS} {ρ₁ : P₂ ⟶ c} {ρ₂ s : P₂ ⟶ v}

/-- A cartesian square of schemes with sides from the big fppf site of `S` commutes in the site. -/
theorem comp_eq_comp_of_isPullback_map
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n)) :
    w ≫ q = t ≫ n :=
  (BigFppfOver.toScheme B S hS).map_injective (by
    rw [Functor.map_comp, Functor.map_comp]; exact sqv.w)

/-- Let `v = c ×[a] o`, and let `s` be an action of the groupoid `P₂ = c ×[a] v` on `v` over `o`.
If `p₁, p₂ : Z ⟶ v` agree in `o`, then `s` maps the point `(p₁ ≫ w, p₂)` of `P₂` to `p₁`. -/
theorem comp_eq_of_comp_descentAction_eq
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n))
    (sq₂ : IsPullback ρ₁ ρ₂ q (w ≫ q)) (hs₁ : s ≫ w = ρ₁) (hst : s ≫ t = ρ₂ ≫ t)
    {Z : BigFppfOver B S hS} {p₁ p₂ : Z ⟶ v} (hp : p₁ ≫ t = p₂ ≫ t)
    (cond : (p₁ ≫ w) ≫ q = p₂ ≫ w ≫ q) :
    sq₂.lift (p₁ ≫ w) p₂ cond ≫ s = p₁ := by
  have hχ₁ : sq₂.lift (p₁ ≫ w) p₂ cond ≫ ρ₁ = p₁ ≫ w := sq₂.lift_fst _ _ cond
  have hχ₂ : sq₂.lift (p₁ ≫ w) p₂ cond ≫ ρ₂ = p₂ := sq₂.lift_snd _ _ cond
  refine (BigFppfOver.toScheme B S hS).map_injective (sqv.hom_ext ?_ ?_)
  · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hs₁, hχ₁]
  · rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (BigFppfOver.toScheme B S hS).map ?_
    rw [Category.assoc, hst, ← Category.assoc, hχ₂, hp]

/-- Let `v = c ×[a] o`, and let `s` be an action of the groupoid `P₂ = c ×[a] v` on `v` over `o`
and over `X`. If `p₁, p₂ : Z ⟶ v` agree in `o`, then they agree in `X`. -/
theorem descentSection_eq_of_comp_eq
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n))
    (sq₂ : IsPullback ρ₁ ρ₂ q (w ≫ q)) (hs₁ : s ≫ w = ρ₁)
    (hs₂ : yoneda.map s ≫ Fst = yoneda.map ρ₂ ≫ Fst) (hst : s ≫ t = ρ₂ ≫ t)
    {Z : BigFppfOver B S hS} {p₁ p₂ : Z ⟶ v} (hp : p₁ ≫ t = p₂ ≫ t) :
    yoneda.map p₁ ≫ Fst = yoneda.map p₂ ≫ Fst := by
  have hwq : w ≫ q = t ≫ n := comp_eq_comp_of_isPullback_map sqv
  have cond : (p₁ ≫ w) ≫ q = p₂ ≫ w ≫ q := by
    rw [Category.assoc, hwq, ← Category.assoc, hp, Category.assoc]
  have key := comp_eq_of_comp_descentAction_eq sqv sq₂ hs₁ hst hp cond
  have hχ₂ : sq₂.lift (p₁ ≫ w) p₂ cond ≫ ρ₂ = p₂ := sq₂.lift_snd _ _ cond
  rw [← key, Functor.map_comp, Category.assoc, hs₂, ← Category.assoc, ← Functor.map_comp, hχ₂]

/-- Two morphisms to `v` that agree on global sections after `p : C ⟶ Γ(v)` agree as morphisms to
`Spec C`. -/
private theorem comp_toSpecΓ_comp_eq_of_appTop_comp_eq {C : CommRingCat.{u}}
    {p : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)} {Z : BigFppfOver B S hS}
    (g₁ g₂ : Z ⟶ v)
    (hg : p ≫ ((BigFppfOver.toScheme B S hS).map g₁).appTop =
      p ≫ ((BigFppfOver.toScheme B S hS).map g₂).appTop) :
    (BigFppfOver.toScheme B S hS).map g₁ ≫
        (((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ Spec.map p) =
      (BigFppfOver.toScheme B S hS).map g₂ ≫
        (((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ Spec.map p) := by
  rw [Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp, ← Spec.map_comp, hg]

/-- A cocartesian square of the rings of global sections of affine schemes gives a cartesian square
of schemes. -/
private theorem isPullback_toSpecΓ_of_isPushout_appTop {V Z A : Scheme.{u}} [IsAffine V]
    [IsAffine Z] [IsAffine A] {w : V ⟶ Z} {q : Z ⟶ A} {C : CommRingCat.{u}} {k : Γ(A, ⊤) ⟶ C}
    {p : C ⟶ Γ(V, ⊤)} (h : IsPushout q.appTop k w.appTop p) :
    IsPullback w (V.toSpecΓ ≫ Spec.map p) q (Spec.map k ≫ A.isoSpec.inv) := by
  refine (h.op.map Scheme.Spec).flip.of_iso' V.isoSpec Z.isoSpec (Iso.refl (Spec C)) A.isoSpec
    (Scheme.isoSpec_hom_naturality w) ?_ (Scheme.isoSpec_hom_naturality q) ?_
  · exact Category.comp_id (V.toSpecΓ ≫ Spec.map p)
  · simp

/-- Let `v ⟶ c ⟶ a` be morphisms of affine objects of the big fppf site of `S`, and let `C` be a
subring of `Γ(v)` under `Γ(a)` with `Γ(v) = Γ(c) ⊗[Γ(a)] C`. Then `Spec C` is an object `o` of the
site, and `v = c ×[a] o`. Two morphisms to `v` that agree on `C` agree in `o`. -/
theorem exists_site_object_of_isPushout_appTop
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hv : IsAffine ((BigFppfOver.toScheme B S hS).obj v))
    {C : CommRingCat.{u}} {k : Γ((BigFppfOver.toScheme B S hS).obj a, ⊤) ⟶ C}
    {p : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)}
    (hpinj : Function.Injective p.hom)
    (hpo : IsPushout ((BigFppfOver.toScheme B S hS).map q).appTop k
      ((BigFppfOver.toScheme B S hS).map w).appTop p) :
    ∃ (o : BigFppfOver B S hS) (n : o ⟶ a) (t : v ⟶ o),
      IsAffine ((BigFppfOver.toScheme B S hS).obj o) ∧
      _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map n) ∧
      IsPullback ((BigFppfOver.toScheme B S hS).map w) ((BigFppfOver.toScheme B S hS).map t)
        ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map n) ∧
      ∀ {Z : BigFppfOver B S hS} (g₁ g₂ : Z ⟶ v),
        p ≫ ((BigFppfOver.toScheme B S hS).map g₁).appTop =
          p ≫ ((BigFppfOver.toScheme B S hS).map g₂).appTop → g₁ ≫ t = g₂ ≫ t := by
  have hmk : Cardinal.mk C ≤ ((BigFppfOver.toScheme B S hS).obj v).size ^ Cardinal.aleph0 :=
    ((Cardinal.mk_le_of_injective hpinj).trans
      (Scheme.mk_sections_le_size ((BigFppfOver.toScheme B S hS).obj v)
        ⟨⊤, isAffineOpen_top _⟩)).trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0)
  have hCsize : B.Contains (Spec C) :=
    Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit C v.left.2 hmk
  have sqSpec := isPullback_toSpecΓ_of_isPushout_appTop hpo
  let κ := Spec.map k ≫ ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv
  obtain ⟨n, hn⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS
    (X := siteObject B S hS hCsize (κ ≫ B.inclusion.map a.hom)) (Y := a) κ rfl
  have hwt : (((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ Spec.map p) ≫
      (κ ≫ B.inclusion.map a.hom) = B.inclusion.map v.hom := by
    rw [← Category.assoc, ← sqSpec.w, Category.assoc,
      BigFppfOver.toScheme_map_comp_hom q, BigFppfOver.toScheme_map_comp_hom w]
  have hoaff : IsAffine ((BigFppfOver.toScheme B S hS).obj
      (siteObject B S hS hCsize (κ ≫ B.inclusion.map a.hom))) :=
    inferInstanceAs (IsAffine (Spec C))
  refine ⟨_, n, BigFppfOver.homMk B S hS hCsize _
    (((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ Spec.map p) hwt, hoaff, ?_, ?_, ?_⟩
  · rw [hn]
    exact _root_.AlgebraicGeometry.isAffineHom_of_isAffine _
  · rwa [hn, BigFppfOver.toScheme_map_homMk]
  · intro Z g₁ g₂ hg
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, BigFppfOver.toScheme_map_homMk]
    exact comp_toSpecΓ_comp_eq_of_appTop_comp_eq g₁ g₂ hg

/-- A sheaf on the big fppf site of `S` is a sheaf for the covering by one surjective flat morphism
locally of finite presentation. -/
private theorem isSheafFor_singleton_of_isSheaf
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : Presheaf.IsSheaf (BigFppfOver.topology B S hS) P)
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (hgs : Surjective ((BigFppfOver.toScheme B S hS).map g))
    (hgf : Flat ((BigFppfOver.toScheme B S hS).map g))
    (hgp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    Presieve.IsSheafFor P (Presieve.singleton g) :=
  ((isSheaf_iff_isSheaf_of_type _ _).1 hP).isSheafFor _
    (sieve_generate_singleton_mem_topology_over_of_flat B S hS g hgs hgf hgp)

/-- The base change of a surjective flat morphism locally of finite presentation is a covering in
the big fppf site of `S`. -/
private theorem generate_singleton_pullback_fst_mem_topology {U T T' : BigFppfOver B S hS}
    (u : U ⟶ T) (g : T' ⟶ T) (hgs : Surjective ((BigFppfOver.toScheme B S hS).map g))
    (hgf : Flat ((BigFppfOver.toScheme B S hS).map g))
    (hgp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    Sieve.generate (Presieve.singleton (pullback.fst u g)) ∈ BigFppfOver.topology B S hS U :=
  have sq := (IsPullback.of_hasPullback u g).map (BigFppfOver.toScheme B S hS)
  sieve_generate_singleton_mem_topology_over_of_flat B S hS _
    (MorphismProperty.of_isPullback sq.flip hgs) (MorphismProperty.of_isPullback sq.flip hgf)
    (MorphismProperty.of_isPullback sq.flip hgp)

/-- A morphism to a sheaf that is compatible with a covering `g : T' ⟶ T` factors through `g`. -/
private theorem exists_yoneda_map_comp_eq {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : Presheaf.IsSheaf (BigFppfOver.topology B S hS) P)
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (hgs : Surjective ((BigFppfOver.toScheme B S hS).map g))
    (hgf : Flat ((BigFppfOver.toScheme B S hS).map g))
    (hgp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g))
    (σ : yoneda.obj T' ⟶ P) (hσ : ∀ ⦃Z : BigFppfOver B S hS⦄ (p₁ p₂ : Z ⟶ T'), p₁ ≫ g = p₂ ≫ g →
      yoneda.map p₁ ≫ σ = yoneda.map p₂ ≫ σ) :
    ∃ ℓ : yoneda.obj T ⟶ P, yoneda.map g ≫ ℓ = σ := by
  obtain ⟨x, hx, -⟩ := (Presieve.isSheafFor_singleton (P := P)).1
    (isSheafFor_singleton_of_isSheaf hP g hgs hgf hgp) (yonedaEquiv σ) (by
      intro Z p₁ p₂ hp
      rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
      exact congrArg yonedaEquiv (hσ p₁ p₂ hp))
  exact ⟨yonedaEquiv.symm x, yonedaEquiv.injective
    (by rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, hx])⟩

/-- Two morphisms from `T` that agree after a covering `g : T' ⟶ T` are equal. -/
private theorem eq_of_comp_eq_of_covering {T' T a : BigFppfOver B S hS} (g : T' ⟶ T)
    (hgs : Surjective ((BigFppfOver.toScheme B S hS).map g))
    (hgf : Flat ((BigFppfOver.toScheme B S hS).map g))
    (hgp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g))
    {x y : T ⟶ a} (hxy : g ≫ x = g ≫ y) : x = y :=
  Presieve.isSeparatedFor_singleton.1 (isSheafFor_singleton_of_isSheaf
    (BigFppfOver.isSheaf_yoneda_obj B S hS a) g hgs hgf hgp).isSeparatedFor hxy

/-- A locally bijective morphism of presheaves that are sheaves is an isomorphism. -/
private theorem isIso_of_isLocallyBijective {P Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : Presheaf.IsSheaf (BigFppfOver.topology B S hS) P)
    (hQ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Q) (φ : P ⟶ Q)
    (hi : Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) φ)
    (hs : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) φ) : IsIso φ := by
  let ψ : (⟨P, hP⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨Q, hQ⟩ := ⟨φ⟩
  have : IsIso ψ := (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hi, hs⟩
  exact inferInstanceAs (IsIso ((sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)).map ψ))

/-- A cartesian square of schemes with sides from the big fppf site of `S` is cartesian in the site.
-/
private theorem exists_lift_of_isPullback_map
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n))
    {Z : BigFppfOver B S hS} (β : Z ⟶ c) (γ : Z ⟶ o) (hβγ : β ≫ q = γ ≫ n) :
    ∃ δ : Z ⟶ v, δ ≫ w = β ∧ δ ≫ t = γ := by
  have hcond : (BigFppfOver.toScheme B S hS).map β ≫ (BigFppfOver.toScheme B S hS).map q =
      (BigFppfOver.toScheme B S hS).map γ ≫ (BigFppfOver.toScheme B S hS).map n := by
    rw [← Functor.map_comp, ← Functor.map_comp, hβγ]
  have hδ : sqv.lift _ _ hcond ≫ B.inclusion.map v.hom = B.inclusion.map Z.hom := by
    rw [← BigFppfOver.toScheme_map_comp_hom w, ← Category.assoc, sqv.lift_fst,
      BigFppfOver.toScheme_map_comp_hom β]
  obtain ⟨δ, hδ'⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS _ hδ
  exact ⟨δ, (BigFppfOver.toScheme B S hS).map_injective
      (by rw [Functor.map_comp, hδ', sqv.lift_fst]),
    (BigFppfOver.toScheme B S hS).map_injective (by rw [Functor.map_comp, hδ', sqv.lift_snd])⟩

/-- Let `v = c ×[a] o` be the base change of `f : X ⟶ Y` to `c`. A morphism `ℓ : o ⟶ X ×[Y] a` over
`a` that induces the projection `v ⟶ X` is locally injective. -/
private theorem isLocallyInjective_of_descentSection
    (hts : Surjective ((BigFppfOver.toScheme B S hS).map t))
    (htf : Flat ((BigFppfOver.toScheme B S hS).map t))
    (htp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t))
    (vsq : IsPullback Fst (yoneda.map w) f (yoneda.map q ≫ h))
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n))
    {ℓ : yoneda.obj o ⟶ pullback f h} (hℓ₁ : yoneda.map t ≫ ℓ ≫ pullback.fst f h = Fst)
    (hℓ₂ : ℓ ≫ pullback.snd f h = yoneda.map n) :
    Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) ℓ := by
  constructor
  intro T x y hxy
  have hxyl : yoneda.map x ≫ ℓ = yoneda.map y ≫ ℓ := by
    apply yonedaEquiv.injective
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
  have hxn : x ≫ n = y ≫ n := by
    refine yoneda.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, ← hℓ₂, ← Category.assoc, ← Category.assoc, hxyl]
  obtain ⟨β, hβw, hβt⟩ := exists_lift_of_isPullback_map sqv (pullback.snd x t ≫ w)
    (pullback.fst x t ≫ y) (by
      rw [Category.assoc, comp_eq_comp_of_isPullback_map sqv, ← Category.assoc,
        ← pullback.condition, Category.assoc, Category.assoc, hxn])
  have hβ : pullback.snd x t = β := descentAction_unique vsq hβw.symm (by
    simp only [← hℓ₁, ← Functor.map_comp_assoc, hβt, ← pullback.condition]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% hxyl])
  have hxy' : pullback.fst x t ≫ x = pullback.fst x t ≫ y := by
    rw [pullback.condition, hβ, hβt]
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generate_singleton_pullback_fst_mem_topology x t hts htf htp)
  rintro Z κ ⟨Z', u, bb, hbb, hfac⟩
  cases hbb
  change κ ≫ x = κ ≫ y
  rw [← hfac, Category.assoc, Category.assoc, hxy']

/-- Let `A₀ ≅ v` be the base change of `f : X ⟶ Y` to `c`, with `c ⟶ a` a covering. A morphism
`ℓ : o ⟶ X ×[Y] a` that induces the canonical morphism `v ⟶ X ×[Y] a` is locally surjective. -/
private theorem isLocallySurjective_of_descentSection
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    {e : A₀ ≅ yoneda.obj v} (hew : e.hom ≫ yoneda.map w = r)
    {σ : yoneda.obj v ⟶ pullback f h} (hσ₁ : σ ≫ pullback.fst f h = e.inv ≫ m)
    (hσ₂ : σ ≫ pullback.snd f h = yoneda.map (w ≫ q))
    {ℓ : yoneda.obj o ⟶ pullback f h} (hℓ : yoneda.map t ≫ ℓ = σ) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) ℓ := by
  constructor
  intro T z
  obtain ⟨g, hg⟩ : ∃ g : T ⟶ a, (pullback.snd f h).app (Opposite.op T) z = g := ⟨_, rfl⟩
  have hz : yonedaEquiv.symm z ≫ pullback.snd f h = yoneda.map g := by
    rw [yonedaEquiv_symm_comp_pullback_snd, hg]
  obtain ⟨α, hα₁, hα₂⟩ := exists_lift_of_descentDatum sq (yonedaEquiv.symm z) hz
    (pullback.fst g q) (pullback.snd g q) pullback.condition
  obtain ⟨β, hβ⟩ : ∃ β : Limits.pullback g q ⟶ v, yoneda.map β = α ≫ e.hom :=
    ⟨yoneda.preimage (α ≫ e.hom), Functor.map_preimage _ _⟩
  have hβw : β ≫ w = pullback.snd g q :=
    yoneda.map_injective (by rw [Functor.map_comp, hβ, Category.assoc, hew, hα₂])
  have hβσ : yoneda.map β ≫ σ = yoneda.map (pullback.fst g q) ≫ yonedaEquiv.symm z := by
    refine pullback.hom_ext ?_ ?_
    · simpa only [Category.assoc, hσ₁, hβ, Iso.hom_inv_id_assoc] using hα₁
    · simp only [Category.assoc, hσ₂, hz, ← Functor.map_comp]
      rw [← Category.assoc, hβw, pullback.condition]
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generate_singleton_pullback_fst_mem_topology g q hqs hqf hqp)
  rintro Z κ ⟨Z', u, bb, hbb, hfac⟩
  cases hbb
  have key : yoneda.map (u ≫ β ≫ t) ≫ ℓ = yoneda.map κ ≫ yonedaEquiv.symm z := by
    simp only [← hfac, Functor.map_comp, Category.assoc, hℓ, hβσ]
  refine ⟨u ≫ β ≫ t, ?_⟩
  rw [← yonedaEquiv_yoneda_map (u ≫ β ≫ t), ← yonedaEquiv_comp, key, ← yonedaEquiv_naturality,
    Equiv.apply_symm_apply]

/-- Let `f : X ⟶ Y` be a morphism of sheaves on the big fppf site of `S`, `h : a ⟶ Y` a morphism,
`q : c ⟶ a` a covering, and let `v` be the base change of `f` to `c`, with its descent datum `s`.
If an object `o` over `a` has `v = c ×[a] o`, and `s` is an action over `o`, then `o` is the base
change of `f` to `a`. See also [SGA, 3 IV 4.6.8]. -/
theorem exists_iso_pullback_of_descentAction
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    {e : A₀ ≅ yoneda.obj v} (hew : e.hom ≫ yoneda.map w = r)
    (sq₂ : IsPullback ρ₁ ρ₂ q (w ≫ q)) (hs₁ : s ≫ w = ρ₁)
    (hs₂ : yoneda.map s ≫ e.inv ≫ m = yoneda.map ρ₂ ≫ e.inv ≫ m)
    (sqv : IsPullback ((BigFppfOver.toScheme B S hS).map w)
      ((BigFppfOver.toScheme B S hS).map t) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n))
    (hst : s ≫ t = ρ₂ ≫ t) :
    ∃ ι : yoneda.obj o ≅ pullback f h, ι.hom ≫ pullback.snd f h = yoneda.map n := by
  have vsq : IsPullback (e.inv ≫ m) (yoneda.map w) f (yoneda.map q ≫ h) :=
    sq.of_iso e (Iso.refl X) (Iso.refl (yoneda.obj c)) (Iso.refl Y) (by simp) (by simp [hew])
      (by simp) (by simp)
  have hwq : w ≫ q = t ≫ n := comp_eq_comp_of_isPullback_map sqv
  obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : yoneda.obj v ⟶ pullback f h,
      σ ≫ pullback.fst f h = e.inv ≫ m ∧ σ ≫ pullback.snd f h = yoneda.map (w ≫ q) :=
    ⟨pullback.lift (e.inv ≫ m) (yoneda.map (w ≫ q))
      (by rw [vsq.w, Functor.map_comp, Category.assoc]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hts := MorphismProperty.of_isPullback (P := @Surjective) sqv hqs
  have htf := MorphismProperty.of_isPullback (P := @Flat) sqv hqf
  have htp := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sqv hqp
  have hsheaf := BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY
  obtain ⟨ℓ, hℓ⟩ := exists_yoneda_map_comp_eq hsheaf t hts htf htp σ fun Z p₁ p₂ hp ↦ by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, hσ₁]
      exact descentSection_eq_of_comp_eq sqv sq₂ hs₁ hs₂ hst hp
    · simp only [Category.assoc, hσ₂, ← Functor.map_comp]
      rw [hwq, ← Category.assoc, hp, Category.assoc]
  have hℓn : ℓ ≫ pullback.snd f h = yoneda.map n := by
    rw [← yoneda.map_preimage (ℓ ≫ pullback.snd f h)]
    refine congrArg yoneda.map (eq_of_comp_eq_of_covering t hts htf htp (yoneda.map_injective ?_))
    rw [Functor.map_comp, Functor.map_preimage, reassoc_of% hℓ, hσ₂, hwq]
  have := isIso_of_isLocallyBijective (BigFppfOver.isSheaf_yoneda_obj B S hS o) hsheaf ℓ
    (isLocallyInjective_of_descentSection hts htf htp vsq sqv
      (by rw [reassoc_of% hℓ, hσ₁]) hℓn)
    (isLocallySurjective_of_descentSection hqs hqf hqp sq hew hσ₁ hσ₂ hℓ)
  exact ⟨asIso ℓ, hℓn⟩

/-- Let `f : X ⟶ Y` be a morphism of sheaves on the big fppf site of `S`, `h : a ⟶ Y` a morphism
and `q : c ⟶ a` a surjective flat morphism locally of finite presentation, with `a` and `c` affine.
If the base change of `f` to `c` is an affine morphism of schemes, then so is the base change of
`f` to `a`. -/
theorem isAffineHom_presheaf_pullback_snd_of_isPullback
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  obtain ⟨v, w, e, hw, hew, P₂, ρ₁, ρ₂, s, sq₂, hs₁, hs₂, C, k, p, hpinj, hpact, hpo⟩ :=
    exists_descentPushout_appTop_of_isPullback (P := @_root_.AlgebraicGeometry.IsAffineHom.{u})
      (fun _ _ g (_ : _root_.AlgebraicGeometry.IsAffineHom g) ↦ (inferInstance : QuasiCompact g))
      (fun _ _ g (_ : _root_.AlgebraicGeometry.IsAffineHom g) ↦ (inferInstance : QuasiSeparated g))
      sq hr ha hc hqs hqf
  have hv : IsAffine ((BigFppfOver.toScheme B S hS).obj v) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map w)
  obtain ⟨o, n, t, hoaff, hnaff, sqv, hsept⟩ :=
    exists_site_object_of_isPushout_appTop ha hc hv hpinj hpo
  obtain ⟨ι, hι⟩ := exists_iso_pullback_of_descentAction hX hY hqs hqf hqp sq hew sq₂
    hs₁ hs₂ sqv (hsept s ρ₂ hpact)
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsAffineHom.{u}) (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  rw [← (Iso.inv_comp_eq ι).2 hι.symm]
  exact MorphismProperty.RespectsIso.precomp _ ι.inv _
    (presheaf_yoneda_map_of_inverseImage B S hS inferInstance n hnaff)

/-- Affine morphisms of schemes descend effectively along the surjective étale morphisms of the big
fppf site of `S`. See also [SGA, 3 X 1.6], [SGA, 3 XVIII 3.13]. -/
@[ega "III 1.4.16" "sufficiency direction", sga "1 VIII 5.6" "sufficiency"]
theorem isEffectiveDescentAlongSurjectiveEtale_isAffineHom
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsAffineHom.{u}) := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsAffineHom.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsZariskiLocalAtTarget (@_root_.AlgebraicGeometry.IsAffineHom.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have : MorphismProperty.DescendsAlong (@_root_.AlgebraicGeometry.IsAffineHom.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_descendsAlong_fpqc _
  refine isEffectiveDescentAlongSurjectiveEtale_of_affineBase_affineSource ?_
  intro X Y f hX hY a c h q ha hc hqs hqe _ A₀ m r sq hr
  obtain ⟨hqf, -, hqp⟩ := Etale.iff_flat_and_formallyUnramified.1 hqe
  exact isAffineHom_presheaf_pullback_snd_of_isPullback hX hY ha hc hqs hqf hqp sq hr

end AlgebraicGeometry.Space

end
