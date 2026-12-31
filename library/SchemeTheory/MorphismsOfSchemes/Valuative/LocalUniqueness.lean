/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Valuative/LocalUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective

/-!
# Morphisms with the same stalk map

* `AlgebraicGeometry.exists_open_eq_of_stalkMap_eq`: two morphisms over a base with the same map on
  the local rings at a point agree on an open neighbourhood of the point, under a finiteness
  hypothesis on the target or the source.

## References

* [Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Two algebra maps from an algebra of finite type that agree after localization at a prime agree
after localization at one element outside the prime. -/
private lemma exists_away_eq_of_localization_eq
    {R B A L : Type u} [CommRing R] [CommRing B] [CommRing A] [CommRing L]
    [Algebra R B] [Algebra R A] [Algebra A L]
    (hft : Algebra.FiniteType R B) (p : Ideal A) [p.IsPrime]
    [IsLocalization p.primeCompl L]
    (φ ψ : B →ₐ[R] A)
    (hmap : (algebraMap A L).comp φ.toRingHom =
      (algebraMap A L).comp ψ.toRingHom) :
    ∃ a : A, a ∉ p ∧
      (algebraMap A (Localization.Away a)).comp φ.toRingHom =
      (algebraMap A (Localization.Away a)).comp ψ.toRingHom := by
  classical
  obtain ⟨S, hS⟩ := hft.out
  let choice (b : B) := (IsLocalization.eq_iff_exists (M := p.primeCompl)
      (R := A) (S := L)).mp (RingHom.congr_fun hmap b)
  let d : B → A := fun b ↦ (Classical.choose (choice b)).1
  have hd1 : ∀ b ∈ S, d b ∉ p := fun b _ ↦ by
    simpa only [d, Ideal.mem_primeCompl_iff] using (Classical.choose (choice b)).property
  have hd2 : ∀ b ∈ S, d b * φ b = d b * ψ b := fun b _ ↦ by
    simpa [d] using Classical.choose_spec (choice b)
  let a : A := ∏ b ∈ S, d b
  have ha : a ∉ p := fun hp ↦ by
    obtain ⟨b, hb, hbp⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
    exact hd1 b hb hbp
  refine ⟨a, ha, RingHom.ext fun b ↦ ?_⟩
  have hgen : b ∈ Algebra.adjoin R (S : Set B) := by rw [hS]; trivial
  change algebraMap A (Localization.Away a) (φ b) =
    algebraMap A (Localization.Away a) (ψ b)
  refine Algebra.adjoin_induction (R := R) (s := (S : Set B))
    (p := fun b _ ↦ algebraMap A (Localization.Away a) (φ b) =
      algebraMap A (Localization.Away a) (ψ b)) (fun b hbS ↦ ?_) (fun r ↦ by simp)
    (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun x y _ _ hx hy ↦ by simp [hx, hy]) hgen
  have hmul : a * φ b = a * ψ b := by
    change (∏ b ∈ S, d b) * φ b = (∏ b ∈ S, d b) * ψ b
    rw [← Finset.mul_prod_erase S d hbS]
    linear_combination (∏ c ∈ S.erase b, d c) * hd2 b hbS
  exact (IsLocalization.eq_iff_exists (M := Submonoid.powers a)
    (R := A) (S := Localization.Away a)).2 ⟨⟨a, 1, by simp⟩, hmul⟩

/-- Two morphisms to an affine scheme agree on an open subscheme `V` if they give the same map from
global sections to sections over `V`. -/
private lemma ι_comp_eq_of_appTop_comp_map_eq {X Y : Scheme.{u}} [IsAffine Y] (f g : X ⟶ Y)
    (V : X.Opens) (h : f.appTop ≫ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op =
      g.appTop ≫ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) : V.ι ≫ f = V.ι ≫ g := by
  have hι : V.ι.appTop = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ V.topIso.inv := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
    exact X.presheaf.map_comp _ _
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hι, ← Category.assoc, h, Category.assoc]

/-- Two morphisms of affine schemes whose maps on global sections agree after inverting `a` agree on
the open where `a` is invertible. -/
private lemma basicOpen_ι_comp_eq_of_away_eq {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f g : X ⟶ Y) (a : Γ(X, ⊤))
    (h : ∀ b, algebraMap Γ(X, ⊤) (Localization.Away a) (f.appTop.hom b) =
      algebraMap Γ(X, ⊤) (Localization.Away a) (g.appTop.hom b)) :
    (X.basicOpen a).ι ≫ f = (X.basicOpen a).ι ≫ g := by
  let : Algebra Γ(X, ⊤) Γ(X, X.basicOpen a) :=
    (X.presheaf.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op).hom.toAlgebra
  have : IsLocalization.Away a Γ(X, X.basicOpen a) :=
    (isAffineOpen_top X).isLocalization_basicOpen a
  let e : Localization.Away a ≃ₐ[Γ(X, ⊤)] Γ(X, X.basicOpen a) :=
    IsLocalization.algEquiv (Submonoid.powers a) _ _
  refine ι_comp_eq_of_appTop_comp_map_eq f g _ (CommRingCat.hom_ext (RingHom.ext fun b ↦ ?_))
  exact (e.commutes _).symm.trans ((congrArg e (h b)).trans (e.commutes _))

/-- Two morphisms of affine schemes over an affine base, with target of finite type, that give the
same germs of functions at a point agree on an open neighbourhood of the point. -/
private lemma exists_open_eq_of_germ_eq_of_affine
    {S X Y : Scheme.{u}} [IsAffine S] [IsAffine X] [IsAffine Y]
    {pX : X ⟶ S} {pY : Y ⟶ S} (f g : X ⟶ Y)
    (hf : f ≫ pY = pX) (hg : g ≫ pY = pX) (x : X)
    (hfg : f.appTop ≫ X.presheaf.germ ⊤ x trivial = g.appTop ≫ X.presheaf.germ ⊤ x trivial)
    [LocallyOfFiniteType pY] :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  let R := Γ(S, ⊤)
  let B := Γ(Y, ⊤)
  let A := Γ(X, ⊤)
  let : Algebra R B := pY.appTop.hom.toAlgebra
  let : Algebra R A := pX.appTop.hom.toAlgebra
  have hcomp : ∀ k : X ⟶ Y, k ≫ pY = pX →
      k.appTop.hom.comp pY.appTop.hom = pX.appTop.hom := fun k hk ↦ by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom (congrArg Scheme.Hom.appTop hk)
  let φ : B →ₐ[R] A :=
    { toRingHom := f.appTop.hom
      commutes' := RingHom.congr_fun (hcomp f hf) }
  let ψ : B →ₐ[R] A :=
    { toRingHom := g.appTop.hom
      commutes' := RingHom.congr_fun (hcomp g hg) }
  have hftRing : pY.appTop.hom.FiniteType := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      pY.finiteType_appLE (isAffineOpen_top S) (isAffineOpen_top Y) le_top
  have hft : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp hftRing
  let p := ((isAffineOpen_top X).primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal
  let : Algebra A (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk (⟨x, trivial⟩ : (⊤ : X.Opens))
  have : IsLocalization p.primeCompl (X.presheaf.stalk x) :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨a, ha, hab⟩ :=
    exists_away_eq_of_localization_eq hft p φ ψ (congrArg CommRingCat.Hom.hom hfg)
  refine ⟨X.basicOpen a, ?_, basicOpen_ι_comp_eq_of_away_eq f g a (RingHom.congr_fun hab)⟩
  rw [← (isAffineOpen_top X).fromSpec_image_basicOpen]
  exact ⟨_, ha, (isAffineOpen_top X).fromSpec_primeIdealOf ⟨x, trivial⟩⟩

/-- The germ at `x` of a pulled back section is determined by the stalk map at `x`. -/
private lemma appLE_comp_germ_eq_of_stalkMap_eq {X Y : Scheme.{u}} (f g : X ⟶ Y) {x : X}
    (h : g x = f x)
    (hfg : f.stalkMap x =
      Y.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes ≫ g.stalkMap x)
    {U : X.Opens} {V : Y.Opens} (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) (hx : x ∈ U) :
    f.appLE V U hf ≫ X.presheaf.germ U x hx = g.appLE V U hg ≫ X.presheaf.germ U x hx := by
  simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  rw [← Scheme.Hom.germ_stalkMap f V x (hf hx), ← Scheme.Hom.germ_stalkMap g V x (hg hx), hfg]
  exact Y.presheaf.germ_stalkSpecializes_assoc (hf hx) _ _

/-- The germ at a point of `U` of a section pulled back along the restriction of `f` to opens `U`
and `V`, in terms of `f`. -/
private lemma resLE_appTop_comp_germ {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) (x : U) :
    (f.resLE V U e).appTop ≫ U.toScheme.presheaf.germ ⊤ x trivial =
      V.topIso.hom ≫ (f.appLE V U e ≫ X.presheaf.germ U x.1 x.2) ≫ (U.stalkIso x).inv := by
  have h : U.topIso.inv ≫ U.toScheme.presheaf.germ ⊤ x trivial =
      X.presheaf.germ U x.1 x.2 ≫ (U.stalkIso x).inv := by
    rw [← Scheme.Opens.germ_stalkIso_inv U ⊤ x trivial, Scheme.Opens.topIso_inv]
    exact X.presheaf.germ_res_assoc _ _ _ _
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Category.assoc, h,
    Category.assoc]

/-- Two morphisms over `S` to a scheme locally of finite type over `S` with the same image of `x`
and the same map on the local rings agree on an open neighbourhood of `x`. -/
private lemma exists_open_eq_of_stalkMap_eq_of_locallyOfFiniteType
    {S X Y : Scheme.{u}} {pX : X ⟶ S} {pY : Y ⟶ S} (f g : X ⟶ Y)
    (hf : f ≫ pY = pX) (hg : g ≫ pY = pX) (x : X) (h : g x = f x)
    (hfg : f.stalkMap x =
      Y.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes ≫ g.stalkMap x)
    [LocallyOfFiniteType pY] :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  obtain ⟨_, ⟨Us : S.Opens, hUs, rfl⟩, hsUs, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pY (f x))) isOpen_univ
  obtain ⟨_, ⟨Uy : Y.Opens, hUy, rfl⟩, hyUy, (hUyS : Uy ≤ pY ⁻¹ᵁ Us)⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hsUs (pY ⁻¹ᵁ Us).2
  obtain ⟨_, ⟨Ux : X.Opens, hUx, rfl⟩, hxUx, hUxO⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x)
      (show x ∈ f ⁻¹ᵁ Uy ⊓ g ⁻¹ᵁ Uy from ⟨hyUy, show g x ∈ Uy from h ▸ hyUy⟩)
      (f ⁻¹ᵁ Uy ⊓ g ⁻¹ᵁ Uy).2
  have hUf : Ux ≤ f ⁻¹ᵁ Uy := hUxO.trans inf_le_left
  have hUg : Ux ≤ g ⁻¹ᵁ Uy := hUxO.trans inf_le_right
  have hres (k : X ⟶ Y) (hU : Ux ≤ k ⁻¹ᵁ Uy) :
      k.resLE Uy Ux hU ≫ pY.resLE Us Uy hUyS =
        (k ≫ pY).resLE Us Ux (hU.trans (k.preimage_mono hUyS)) :=
    Scheme.Hom.resLE_comp_resLE _ _ _ _
  have : IsAffine Us.toScheme := hUs
  have : IsAffine Ux.toScheme := hUx
  have : IsAffine Uy.toScheme := hUy
  have : LocallyOfFiniteType (pY.resLE Us Uy hUyS) := inferInstance
  obtain ⟨U', hxU', hU'⟩ := exists_open_eq_of_germ_eq_of_affine (f.resLE Uy Ux hUf)
    (g.resLE Uy Ux hUg) (hres f hUf) ((hres g hUg).trans (by simp only [hf, hg])) ⟨x, hxUx⟩ (by
      rw [resLE_appTop_comp_germ, resLE_appTop_comp_germ,
        appLE_comp_germ_eq_of_stalkMap_eq f g h hfg hUf hUg hxUx])
  have hcomp : (U'.ι ≫ Ux.ι) ≫ f = (U'.ι ≫ Ux.ι) ≫ g := by
    simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι] using congrArg (· ≫ Uy.ι) hU'
  refine ⟨Ux.ι ''ᵁ U', ⟨⟨x, hxUx⟩, hxU', rfl⟩, ?_⟩
  have hι : (Ux.ι.isoImage U').inv ≫ (U'.ι ≫ Ux.ι) = (Ux.ι ''ᵁ U').ι := by
    rw [← Category.assoc, Scheme.Opens.isoImage_ι_inv_ι]
    simp
  simpa only [← hι, Category.assoc] using congrArg ((Ux.ι.isoImage U').inv ≫ ·) hcomp

/-- **Stacks 0BX6.** Let `f` and `g` be morphisms over `S` from `X` to `Y` with the same image of
`x` and the same map on the local rings. If `Y` is locally of finite type over `S`, or `X` is
integral, locally Noetherian, or reduced with finitely many irreducible components, then `f` and `g`
agree on an open neighbourhood of `x`. -/
@[stacks 0BX6 "local_uniqueness", ega "I 6.5.1" "(i)"]
theorem exists_open_eq_of_stalkMap_eq
    {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S) (f g : X ⟶ Y)
    (hf : f ≫ pY = pX) (hg : g ≫ pY = pX)
    (x : X) (y : Y) (hfx : f x = y) (hgx : g x = y)
    (hfg : f.stalkMap x =
      Y.presheaf.stalkSpecializes
        (Inseparable.of_eq (hfx.trans hgx.symm).symm).specializes ≫ g.stalkMap x)
    (h : LocallyOfFiniteType pY ∨ IsIntegral X ∨ IsLocallyNoetherian X ∨
      (IsReduced X ∧ (irreducibleComponents X).Finite)) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  rcases h with _ | _ | _ | ⟨_, hX⟩
  · exact exists_open_eq_of_stalkMap_eq_of_locallyOfFiniteType f g hf hg x (hgx.trans hfx.symm) hfg
  · exact spread_out_unique_of_isGermInjective f g (hfx.trans hgx.symm) hfg
  · exact spread_out_unique_of_isGermInjective f g (hfx.trans hgx.symm) hfg
  · have := X.isGermInjective_of_isReduced_of_finite_irreducibleComponents hX
    exact spread_out_unique_of_isGermInjective f g (hfx.trans hgx.symm) hfg

end AlgebraicGeometry

end
