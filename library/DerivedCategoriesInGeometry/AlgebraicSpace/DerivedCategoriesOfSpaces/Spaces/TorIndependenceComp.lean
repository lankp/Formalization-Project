/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceSchemeConverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependenceComp
public import Preliminaries.MoreOnAlgebra.TorIndependence

/-!
# Tor independence of algebraic spaces along a composition

Let `U ⟶ V ⟶ W` and `W' ⟶ W` be morphisms of algebraic spaces and let `V' = V ×_W W'`. If `V` and
`W'` are Tor independent over `W`, and `U` and `V'` are Tor independent over `V`, then `U` and `W'`
are Tor independent over `W` (used in Stacks 0E5E and 0E5F).

## Main results

* `AlgebraicGeometry.Space.torIndependent_comp_of_isPullback`: Tor independence along a composition,
  for algebraic spaces.
* `AlgebraicGeometry.Space.torIndependent_comp_right_of_isPullback`: the same along a horizontal
  composition of cartesian squares.
* `AlgebraicGeometry.Space.TorIndependent.symm`: Tor independence is symmetric.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] {V W V' W' W₀ V₀ : C} {q : V ⟶ W} {c : W₀ ⟶ W} {bV : V₀ ⟶ V}
  {vw : V₀ ⟶ W₀}

/-- Let `V' = V ×_W W'`, `P = W' ×_W W₀` and `Q = V' ×_V V₀`, and let `V₀ ⟶ V` and `V₀ ⟶ W₀` agree
over `W`. For `x : X₀ ⟶ P`, the fibre product `V₀ ×_{W₀} X₀` is the base change of `x` along a
morphism `Q ⟶ P`. -/
theorem exists_isPullback_of_charts {s : W' ⟶ W} {π₁ : V' ⟶ V} {π₂ : V' ⟶ W'}
    (sq : IsPullback π₁ π₂ q s) (hc : vw ≫ c = bV ≫ q) {P : C} {f₁ : P ⟶ W'} {f₂ : P ⟶ W₀}
    (sqP : IsPullback f₁ f₂ s c) {Q : C} {t₁ : Q ⟶ V'} {t₂ : Q ⟶ V₀} (sqQ : IsPullback t₁ t₂ π₁ bV)
    {X₀ Y₀ : C} {x : X₀ ⟶ P} {xw : X₀ ⟶ W₀} (hx : x ≫ f₂ = xw) {a : Y₀ ⟶ V₀} {b : Y₀ ⟶ X₀}
    (sqY : IsPullback a b vw xw) :
    ∃ (e : Y₀ ⟶ Q) (j : Q ⟶ P), e ≫ t₂ = a ∧ IsPullback e b j x := by
  have hR := sqQ.paste_horiz sq.flip
  rw [← hc] at hR
  have hj : (t₁ ≫ π₂) ≫ s = (t₂ ≫ vw) ≫ c := by rw [hR.w, Category.assoc]
  have hJ : IsPullback (sqP.lift _ _ hj) t₂ f₂ vw :=
    IsPullback.of_right (by rw [sqP.lift_fst]; exact hR) (sqP.lift_snd _ _ hj) sqP
  have he : (b ≫ x) ≫ f₂ = a ≫ vw := by rw [Category.assoc, hx, sqY.w]
  refine ⟨hJ.lift _ _ he, _, hJ.lift_snd _ _ he,
    IsPullback.of_right ?_ (hJ.lift_fst _ _ he) hJ.flip⟩
  rw [hJ.lift_snd, hx]
  exact sqY

/-- Let `P = V ×_W W₀` and `v : V₀ ⟶ P`. For `p : U ⟶ V`, the fibre product `U ×_V V₀` is the base
change of `v` along the projection of `U ×_W W₀` to `P`. -/
theorem exists_isPullback_comp_of_chart {U : C} {p : U ⟶ V} {P P' R : C} {d₁ : P ⟶ V} {d₂ : P ⟶ W₀}
    (sqP : IsPullback d₁ d₂ q c) {n₁ : P' ⟶ U} {n₂ : P' ⟶ W₀} (sqP' : IsPullback n₁ n₂ (p ≫ q) c)
    {v : V₀ ⟶ P} (hv₁ : v ≫ d₁ = bV) (hv₂ : v ≫ d₂ = vw) {g₁ : R ⟶ U} {g₂ : R ⟶ V₀}
    (sqR : IsPullback g₁ g₂ p bV) :
    ∃ (k : R ⟶ P') (m : P' ⟶ P), k ≫ n₁ = g₁ ∧ k ≫ n₂ = g₂ ≫ vw ∧ IsPullback k g₂ m v := by
  have hm : (n₁ ≫ p) ≫ q = n₂ ≫ c := by rw [Category.assoc, sqP'.w]
  have hM : IsPullback (sqP.lift _ _ hm) n₁ d₁ p :=
    IsPullback.of_right (by rw [sqP.lift_snd]; exact sqP'.flip) (sqP.lift_fst _ _ hm) sqP.flip
  have hk : g₁ ≫ p ≫ q = (g₂ ≫ vw) ≫ c := by
    rw [← Category.assoc, sqR.w, ← hv₁, ← hv₂, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, sqP.w]
  refine ⟨sqP'.lift _ _ hk, _, sqP'.lift_fst _ _ hk, sqP'.lift_snd _ _ hk,
    IsPullback.of_right ?_ (sqP.hom_ext ?_ ?_) hM.flip⟩
  · rw [sqP'.lift_fst, hv₁]
    exact sqR
  · rw [Category.assoc, sqP.lift_fst, ← Category.assoc, sqP'.lift_fst, sqR.w, Category.assoc, hv₁]
  · rw [Category.assoc, sqP.lift_snd, sqP'.lift_snd, Category.assoc, hv₂]

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A base change of a surjective morphism of algebraic spaces is surjective, for a cartesian
square of presheaves whose four corners are algebraic spaces. -/
theorem isSurjective_of_isPullback_of_isAlgebraicSpace
    {X' X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hZ : IsAlgebraicSpace B S hS Z) (hY : IsAlgebraicSpace B S hS Y)
    {p : X' ⟶ X} {f' : X' ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y} (h : IsPullback p f' f g)
    (hf : IsSurjective B S hS f) : IsSurjective B S hS f' :=
  isSurjective_of_isPullback B S hS (W := ⟨X', hX'⟩) (Z := ⟨X, hX⟩) (X := ⟨Z, hZ⟩) (Y := ⟨Y, hY⟩)
    (p := ObjectProperty.homMk p) (q := ObjectProperty.homMk f') (g := ObjectProperty.homMk f)
    (f := ObjectProperty.homMk g) (IsPullback.of_map_of_faithful (ObjectProperty.ι _) h) hf

/-- Tor independence of two algebraic spaces over a base is symmetric. -/
theorem TorIndependent.symm {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {hG : IsAlgebraicSpace B S hS G}
    {hH : IsAlgebraicSpace B S hS H} {f : F ⟶ H} {g : G ⟶ H}
    (h : TorIndependent hF hG hH f g) : TorIndependent hG hF hH g f := by
  intro y x hyx
  obtain ⟨φ, ψ, hφ, hψ, htor⟩ := h x y hyx.symm
  refine ⟨ψ, φ, hψ, hφ, ?_⟩
  let e₁ := eqToHom (congrArg (etaleLocalRing B S hS H) hyx.symm)
  let e₂ := eqToHom (congrArg (etaleLocalRing B S hS H) hyx)
  have he : ∀ r, e₂.hom (e₁.hom r) = r := fun r ↦ by
    change (e₁ ≫ e₂).hom r = r
    simp [e₁, e₂]
  let : Algebra (etaleLocalRing B S hS H (geometricPointMap f x))
      (etaleLocalRing B S hS F x) := φ.toAlgebra
  let : Algebra (etaleLocalRing B S hS H (geometricPointMap f x))
      (etaleLocalRing B S hS G y) := ((e₁ ≫ CommRingCat.ofHom ψ).hom).toAlgebra
  let : Algebra (etaleLocalRing B S hS H (geometricPointMap g y))
      (etaleLocalRing B S hS G y) := ψ.toAlgebra
  let : Algebra (etaleLocalRing B S hS H (geometricPointMap g y))
      (etaleLocalRing B S hS F x) := ((e₂ ≫ CommRingCat.ofHom φ).hom).toAlgebra
  exact (torIndependent_congr _ _ _ _ _ _
    (eqToIso (congrArg (etaleLocalRing B S hS H) hyx.symm)).commRingCatIsoToRingEquiv
    (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) (fun r ↦ congrArg φ (he r).symm)).mp
    (RingTheory.TorIndependence.TorIndependent.symm htor)

/-- Every algebraic space has an étale surjective chart by a scheme. -/
theorem exists_isEtale_isSurjective_chart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F),
      IsEtale B S hS f ∧ IsSurjective B S hS f := by
  obtain ⟨U, f, hfS, hfE⟩ := hF.exists_atlas
  exact ⟨U, f, (isEtale_iff_presheaf_of_yoneda B S hS f).2 hfE,
    isSurjective_of_presheafSurjective B S hS f hfS⟩

/-- For `a : A ⟶ C` and an étale `c : W₀ ⟶ C` of algebraic spaces with `W₀` a scheme chart, the
pullback `A ×_C W₀` is an algebraic space with étale first projection, and has an étale
surjective scheme chart `V₀` whose composite to `A` is étale. -/
private theorem exists_chart_pullback {A C : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hC : IsAlgebraicSpace B S hS C) {W₀ : BigFppfOver B S hS}
    (a : A ⟶ C) (c : yoneda.obj W₀ ⟶ C) (hc : IsEtale B S hS c) :
    IsAlgebraicSpace B S hS (pullback a c) ∧ IsEtale B S hS (pullback.fst a c) ∧
      ∃ (V₀ : BigFppfOver B S hS) (v : yoneda.obj V₀ ⟶ pullback a c) (b : yoneda.obj V₀ ⟶ A)
        (w : V₀ ⟶ W₀), b = v ≫ pullback.fst a c ∧ IsEtale B S hS v ∧ IsSurjective B S hS v ∧
          IsEtale B S hS b ∧ yoneda.map w = v ≫ pullback.snd a c ∧ yoneda.map w ≫ c = b ≫ a := by
  have hP := isAlgebraicSpace_pullback B S hS a c hA (isAlgebraicSpace_yoneda B S hS W₀) hC
  have sq : IsPullback (pullback.fst a c) (pullback.snd a c) a c := IsPullback.of_hasPullback _ _
  have hfst := isEtale_of_isPullback_of_isAlgebraicSpace B S hS sq hP hA
    (isAlgebraicSpace_yoneda B S hS W₀) hC hc
  obtain ⟨V₀, v, hvE, hvS⟩ := exists_isEtale_isSurjective_chart B S hS hP
  refine ⟨hP, hfst, V₀, v, _, yoneda.preimage (v ≫ pullback.snd a c), rfl, hvE, hvS,
    isEtale_comp B S hS hvE hfst, yoneda.map_preimage _, ?_⟩
  rw [yoneda.map_preimage, Category.assoc, ← sq.w, Category.assoc]

/-- Tor independence of scheme charts along a composition. In the situation of
`torIndependent_comp_of_isPullback`, let `W₀ ⟶ W`, `V₀ ⟶ V`, `U₀ ⟶ U` and `X₀ ⟶ W'` be étale charts
by schemes with morphisms `U₀ ⟶ V₀ ⟶ W₀` and `X₀ ⟶ W₀` over the given ones, and let `X₀` be étale
over `W' ×_W W₀`. Then `U₀` and `X₀` are Tor independent over `W₀`. -/
private theorem torIndependent_toScheme_comp_of_charts {U V W W' V' : AlgebraicSpaces B S hS}
    {p : U ⟶ V} {q : V ⟶ W} {s : W' ⟶ W} {π₁ : V' ⟶ V} {π₂ : V' ⟶ W'}
    (sq : IsPullback π₁.hom π₂.hom q.hom s.hom)
    (hqs : TorIndependent V.2 W'.2 W.2 q.hom s.hom) (hp : TorIndependent U.2 V'.2 V.2 p.hom π₁.hom)
    {W₀ V₀ U₀ X₀ : BigFppfOver B S hS} {c : yoneda.obj W₀ ⟶ W.1} (hcE : IsEtale B S hS c)
    {bV : yoneda.obj V₀ ⟶ V.1} (hbV : IsEtale B S hS bV) {vw : V₀ ⟶ W₀}
    (hcV : yoneda.map vw ≫ c = bV ≫ q.hom) {bU : yoneda.obj U₀ ⟶ U.1} (hbU : IsEtale B S hS bU)
    {uv : U₀ ⟶ V₀} (hcU : yoneda.map uv ≫ bV = bU ≫ p.hom) {bX : yoneda.obj X₀ ⟶ W'.1}
    (hbX : IsEtale B S hS bX) {xw : X₀ ⟶ W₀} (hcX : yoneda.map xw ≫ c = bX ≫ s.hom)
    {x : yoneda.obj X₀ ⟶ pullback s.hom c} (hx : IsEtale B S hS x)
    (hxw : x ≫ pullback.snd s.hom c = yoneda.map xw) :
    AlgebraicGeometry.TorIndependent
      ((BigFppfOver.toScheme B S hS).map uv ≫ (BigFppfOver.toScheme B S hS).map vw)
      ((BigFppfOver.toScheme B S hS).map xw) := by
  have hy := isAlgebraicSpace_yoneda B S hS
  have hQ := isAlgebraicSpace_pullback B S hS π₁.hom bV V'.2 (hy V₀) V.2
  have sqQ : IsPullback (pullback.fst π₁.hom bV) (pullback.snd π₁.hom bV) π₁.hom bV :=
    IsPullback.of_hasPullback _ _
  have sqY := IsPullback.of_hasPullback vw xw
  obtain ⟨e, j, he, sqe⟩ := IsPullback.exists_isPullback_of_charts sq hcV
    (IsPullback.of_hasPullback s.hom c) sqQ hxw (sqY.map yoneda)
  have heE : IsEtale B S hS (e ≫ pullback.fst π₁.hom bV) := isEtale_comp B S hS
    (isEtale_of_isPullback_of_isAlgebraicSpace B S hS sqe (hy _) hQ (hy X₀)
      (isAlgebraicSpace_pullback B S hS s.hom c W'.2 (hy W₀) W.2) hx)
    (isEtale_of_isPullback_of_isAlgebraicSpace B S hS sqQ hQ V'.2 (hy V₀) V.2 hbV)
  have h₁ := (torIndependent_iff_forall_etale_diagram B S hS q s).mp hqs ⟨_, hy V₀⟩ ⟨_, hy X₀⟩
    ⟨_, hy W₀⟩ (ObjectProperty.homMk bV) (ObjectProperty.homMk bX) (ObjectProperty.homMk c)
    (ObjectProperty.homMk (yoneda.map vw)) (ObjectProperty.homMk (yoneda.map xw))
    hbV hbX hcE hcV hcX
  have h₂ := (torIndependent_iff_forall_etale_diagram B S hS p π₁).mp hp ⟨_, hy U₀⟩
    ⟨_, hy (pullback vw xw)⟩ ⟨_, hy V₀⟩ (ObjectProperty.homMk bU) (ObjectProperty.homMk (e ≫ _))
    (ObjectProperty.homMk bV) (ObjectProperty.homMk (yoneda.map uv))
    (ObjectProperty.homMk (yoneda.map (pullback.fst vw xw))) hbU heE hbV hcU
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) sqQ.w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ bV) he)))).symm
  exact AlgebraicGeometry.TorIndependent.comp_of_isPullback (sqY.map (BigFppfOver.toScheme B S hS))
    (torIndependent_scheme_of_torIndependent_yoneda B S hS vw xw h₁)
    (torIndependent_scheme_of_torIndependent_yoneda B S hS uv _ h₂)

/-- **Tor independence along a composition.** Let `U ⟶ V ⟶ W` and `W' ⟶ W` be morphisms of
algebraic spaces and `V' = V ×_W W'`. If `V` and `W'` are Tor independent over `W`, and `U` and
`V'` are Tor independent over `V`, then `U` and `W'` are Tor independent over `W`. -/
theorem torIndependent_comp_of_isPullback {U V W W' V' : AlgebraicSpaces B S hS}
    (p : U ⟶ V) (q : V ⟶ W) (s : W' ⟶ W) (π₁ : V' ⟶ V) (π₂ : V' ⟶ W')
    (sq : IsPullback π₁.hom π₂.hom q.hom s.hom)
    (hqs : TorIndependent V.2 W'.2 W.2 q.hom s.hom)
    (hp : TorIndependent U.2 V'.2 V.2 p.hom π₁.hom) :
    TorIndependent U.2 W'.2 W.2 (p.hom ≫ q.hom) s.hom := by
  have hy := isAlgebraicSpace_yoneda B S hS
  -- charts of `W`, of `V ×_W W₀`, of `W' ×_W W₀` and of `U ×_V V₀`
  obtain ⟨W₀, c, hcE, hcS⟩ := exists_isEtale_isSurjective_chart B S hS W.2
  obtain ⟨hPV, -, V₀, v₁, bV, vw, hbVd, hv₁E, hv₁S, hbV, hvw, hcV⟩ :=
    exists_chart_pullback B S hS V.2 W.2 q.hom c hcE
  obtain ⟨hPX, -, X₀, x₁, bX, xw, hbXd, hx₁E, hx₁S, hbX, hxw, hcX⟩ :=
    exists_chart_pullback B S hS W'.2 W.2 s.hom c hcE
  obtain ⟨hPU, -, U₀, u₁, bU, uv, hbUd, hu₁E, hu₁S, hbU, huv, hcU⟩ :=
    exists_chart_pullback B S hS U.2 V.2 p.hom bV hbV
  have hsch := torIndependent_toScheme_comp_of_charts B S hS sq hqs hp hcE hbV hcV hbU hcU hbX hcX
    hx₁E hxw.symm
  rw [← Functor.map_comp] at hsch
  have hPU' := isAlgebraicSpace_pullback B S hS (p.hom ≫ q.hom) c U.2 (hy W₀) W.2
  have sqPU' := IsPullback.of_hasPullback (p.hom ≫ q.hom) c
  obtain ⟨k, m, hk₁, hk₂, sqk⟩ := IsPullback.exists_isPullback_comp_of_chart
    (IsPullback.of_hasPullback q.hom c) sqPU' hbVd.symm hvw.symm
    (IsPullback.of_hasPullback p.hom bV)
  have hkE := isEtale_of_isPullback_of_isAlgebraicSpace B S hS sqk hPU hPU' (hy V₀) hPV hv₁E
  have hkS := isSurjective_of_isPullback_of_isAlgebraicSpace B S hS hPU (hy V₀) hPU' hPV sqk.flip
    hv₁S
  exact torIndependent_of_torIndependent_scheme_diagram B S hS
    (X := U) (Y := W') (Bs := W) (PX := ⟨_, hPU'⟩) (PY := ⟨_, hPX⟩)
    (ObjectProperty.homMk (p.hom ≫ q.hom)) s c bU (uv ≫ vw) bX xw
    (ObjectProperty.homMk (pullback.fst (p.hom ≫ q.hom) c)) (pullback.snd (p.hom ≫ q.hom) c)
    (ObjectProperty.homMk (pullback.fst s.hom c)) (pullback.snd s.hom c) (u₁ ≫ k) x₁
    sqPU' (IsPullback.of_hasPullback _ _)
    (by rw [Category.assoc]; exact (congrArg (u₁ ≫ ·) hk₁).trans hbUd.symm)
    (by rw [Category.assoc, hk₂, ← Category.assoc, ← huv, Functor.map_comp])
    hbXd.symm hxw.symm hcE hcS hbU hbX (isEtale_comp B S hS hu₁E hkE)
    (isSurjective_comp B S hS hu₁S hkS) hx₁E hx₁S hsch

/-- **Tor independence along a horizontal composition.** For a cartesian square
`X' = X ×_Y Y'` with `f : X ⟶ Y` and `h : Y' ⟶ Y` Tor independent, and with the base change
`f' : X' ⟶ Y'` Tor independent of `h' : Y'' ⟶ Y'`, the morphisms `f` and `h ∘ h'` are Tor
independent. -/
theorem torIndependent_comp_right_of_isPullback {X Y Y' Y'' X' : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (h : Y' ⟶ Y) (h' : Y'' ⟶ Y') (g : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback g.hom f'.hom f.hom h.hom)
    (hfh : TorIndependent X.2 Y'.2 Y.2 f.hom h.hom)
    (hf'h' : TorIndependent X'.2 Y''.2 Y'.2 f'.hom h'.hom) :
    TorIndependent X.2 Y''.2 Y.2 f.hom (h'.hom ≫ h.hom) :=
  (torIndependent_comp_of_isPullback B S hS h' h f f' g sq.flip hfh.symm hf'h'.symm).symm

end AlgebraicGeometry.Space

end
