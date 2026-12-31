/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraFullChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover

/-!
# Points defined by a morphism of direct image algebras

Let $X$ be an algebraic space, $Y$ representable over $X$ and $Z$ affine over $X$, and let $\varphi$
be a morphism from the direct image algebra of $\mathcal O_Z$ to that of $\mathcal O_Y$. For each
affine étale chart $V$ of $X$ it gives a morphism $Y \times_X V \to Z \times_X V$. These morphisms
are compatible, so a point of $Y$ defines a point of $Z$ which does not depend on the chart.

## Main results

* `AlgebraicGeometry.Space.pushforwardAlgebraSectionsIso_naturality`: the sections of a direct image
  algebra over a chart are natural in the chart.
* `AlgebraicGeometry.Space.chartHom_smallBaseChange_naturality`: the morphisms $Y \times_X V \to Z
  \times_X V$ commute with base change.
* `AlgebraicGeometry.Space.chartPoint_eq`: the point of $Z$ does not depend on the chart.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A commutative square stays commutative after composition with isomorphisms at its four corners.
-/
private theorem comp_conj_eq_conj_comp {C : Type*} [Category C]
    {PZV PZW PYV PYW GZV GZW GYV GYW : C}
    (iZV : PZV ≅ GZV) (iZW : PZW ≅ GZW) (iYV : PYV ≅ GYV) (iYW : PYW ≅ GYW)
    {rZ : PZV ⟶ PZW} {rY : PYV ⟶ PYW} {b : GZV ⟶ GZW} {a : GYV ⟶ GYW}
    {fV : PZV ⟶ PYV} {fW : PZW ⟶ PYW}
    (hZ : rZ ≫ iZW.hom = iZV.hom ≫ b) (hY : rY ≫ iYW.hom = iYV.hom ≫ a)
    (hf : rZ ≫ fW = fV ≫ rY) :
    b ≫ iZW.inv ≫ fW ≫ iYW.hom = (iZV.inv ≫ fV ≫ iYV.hom) ≫ a := by
  have hb : b ≫ iZW.inv = iZV.inv ≫ rZ := by
    rw [Iso.comp_inv_eq, Category.assoc, hZ, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hb, Category.assoc, Category.assoc, ← Category.assoc rZ fW,
    hf, Category.assoc, hY, Category.assoc]

/-! ### Compatibility of the morphisms over charts -/

/-- For a morphism $V \to W$ of étale charts, the restriction map of the direct image algebra of
$\mathcal O_Y$ is the pullback of functions along $Y \times_X V \to Y \times_X W$. -/
theorem pushforwardAlgebraSectionsIso_naturality {X : AlgebraicSpaces B S hS} (Y : Over X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    {V W : SmallEtale B S hS X.1} (k : V ⟶ W)
    (a : hY.pullback V.1.hom ⟶ hY.pullback W.1.hom)
    (ha₁ : yoneda.map a ≫ hY.fst W.1.hom = hY.fst V.1.hom)
    (ha₂ : a ≫ hY.snd W.1.hom = hY.snd V.1.hom ≫ k.hom.left) :
    (pushforwardAlgebra B S hS Y).right.obj.map k.op ≫
        (pushforwardAlgebraSectionsIso B S hS Y hY V).hom =
      (pushforwardAlgebraSectionsIso B S hS Y hY W).hom ≫
        ((BigFppfOver.toScheme B S hS).map a).appTop := by
  let := isContinuous_smallBaseChange B S hS Y.hom hY
  refine Eq.trans (((smallEtaleRingedToposHomRepresentableRingIso B S hS Y.hom hY).app
    (smallEtaleRingedTopos B S hS Y.left).O).hom.hom.naturality k.op) ?_
  refine congrArg (fun m : hY.pullback V.1.hom ⟶ hY.pullback W.1.hom ↦
    (pushforwardAlgebraSectionsIso B S hS Y hY W).hom ≫
      ((BigFppfOver.toScheme B S hS).map m).appTop) ?_
  exact hY.hom_ext ((smallBaseChange_map_fst B S hS Y.hom hY k).trans ha₁.symm)
    ((smallBaseChange_map_snd B S hS Y.hom hY k).trans ha₂.symm)

/-- For a morphism $W \to V$ of étale charts with $V$ affine, the morphisms $Y \times_X W \to Z
\times_X W$ and $Y \times_X V \to Z \times_X V$ defined by $\varphi$ commute with the base changes
of $W \to V$. -/
theorem chartHom_smallBaseChange_naturality {X : AlgebraicSpaces B S hS} {Y : Over X}
    (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    {V W : SmallEtale B S hS X.1} (k : W ⟶ V)
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V))
    (mV : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom)
    (hmV : ((BigFppfOver.toScheme B S hS).map mV).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
        φ.right.hom.app (op V) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V).hom)
    (mW : hY.pullback W.1.hom ⟶ hZ.pullback W.1.hom)
    (hmW : ((BigFppfOver.toScheme B S hS).map mW).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ W).inv ≫
        φ.right.hom.app (op W) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY W).hom)
    (a : hY.pullback W.1.hom ⟶ hY.pullback V.1.hom)
    (ha₁ : yoneda.map a ≫ hY.fst V.1.hom = hY.fst W.1.hom)
    (ha₂ : a ≫ hY.snd V.1.hom = hY.snd W.1.hom ≫ k.hom.left)
    (b : hZ.pullback W.1.hom ⟶ hZ.pullback V.1.hom)
    (hb₁ : yoneda.map b ≫ hZ.fst V.1.hom = hZ.fst W.1.hom)
    (hb₂ : b ≫ hZ.snd V.1.hom = hZ.snd W.1.hom ≫ k.hom.left) :
    mW ≫ b = a ≫ mV := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hZ.pullback V.1.hom)) :=
    isAffine_smallBaseChange_obj B S hS Z.obj.hom hZ Z.property V hV
  refine (BigFppfOver.toScheme B S hS).map_injective (AlgebraicGeometry.ext_of_isAffine ?_)
  refine Eq.trans ((congrArg (fun m ↦ Scheme.Hom.appTop m)
    ((BigFppfOver.toScheme B S hS).map_comp mW b)).trans (Scheme.Hom.comp_appTop _ _)) ?_
  refine Eq.trans ?_ ((congrArg (fun m ↦ Scheme.Hom.appTop m)
    ((BigFppfOver.toScheme B S hS).map_comp a mV)).trans (Scheme.Hom.comp_appTop _ _)).symm
  rw [hmV, hmW]
  exact comp_conj_eq_conj_comp _ _ _ _
    (pushforwardAlgebraSectionsIso_naturality B S hS Z.obj hZ k b hb₁ hb₂)
    (pushforwardAlgebraSectionsIso_naturality B S hS Y hY k a ha₁ ha₂)
    (φ.right.hom.naturality k.op)

/-! ### The points of `Z` -/

/-- Let $V_j \to V$ be a morphism of étale charts with $V$ affine. A point of $Y \times_X V$ and a
point of $Y \times_X V_j$ with the same images in $Y$ and $V$ define the same point of $Z$. -/
private theorem chartPoint_eq_of_chartMap {X : AlgebraicSpaces B S hS} {Y : Over X}
    (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    {V Vj : SmallEtale B S hS X.1} (κ : Vj ⟶ V)
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V))
    (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom)
    (hm : ((BigFppfOver.toScheme B S hS).map m).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
        φ.right.hom.app (op V) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V).hom)
    (mj : hY.pullback Vj.1.hom ⟶ hZ.pullback Vj.1.hom)
    (hmj : ((BigFppfOver.toScheme B S hS).map mj).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ Vj).inv ≫
        φ.right.hom.app (op Vj) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY Vj).hom)
    (a : hY.pullback Vj.1.hom ⟶ hY.pullback V.1.hom)
    (ha₁ : yoneda.map a ≫ hY.fst V.1.hom = hY.fst Vj.1.hom)
    (ha₂ : a ≫ hY.snd V.1.hom = hY.snd Vj.1.hom ≫ κ.hom.left)
    (b : hZ.pullback Vj.1.hom ⟶ hZ.pullback V.1.hom)
    (hb₁ : yoneda.map b ≫ hZ.fst V.1.hom = hZ.fst Vj.1.hom)
    (hb₂ : b ≫ hZ.snd V.1.hom = hZ.snd Vj.1.hom ≫ κ.hom.left)
    {T : BigFppfOver B S hS} (c : T ⟶ hY.pullback V.1.hom) (cj : T ⟶ hY.pullback Vj.1.hom)
    (hfst : yoneda.map cj ≫ hY.fst Vj.1.hom = yoneda.map c ≫ hY.fst V.1.hom)
    (hsnd : cj ≫ hY.snd Vj.1.hom ≫ κ.hom.left = c ≫ hY.snd V.1.hom) :
    yoneda.map c ≫ yoneda.map m ≫ hZ.fst V.1.hom =
      yoneda.map cj ≫ yoneda.map mj ≫ hZ.fst Vj.1.hom := by
  have hc : cj ≫ a = c :=
    hY.hom_ext (by rw [yoneda.map_comp, Category.assoc, ha₁, hfst])
      (by rw [Category.assoc, ha₂, hsnd])
  rw [← hc, yoneda.map_comp cj a, Category.assoc, ← Category.assoc (yoneda.map a),
    ← yoneda.map_comp,
    ← chartHom_smallBaseChange_naturality B S hS Z hY hZ φ κ hV m hm mj hmj a ha₁ ha₂ b hb₁ hb₂,
    yoneda.map_comp mj b, Category.assoc, hb₁]

/-- Two morphisms from $T$ to étale charts $V_1$ and $V_2$ which define the same point of $X$ factor
through one étale chart over both. -/
theorem exists_chart_pair_factor {X : AlgebraicSpaces B S hS} (V₁ V₂ : SmallEtale B S hS X.1)
    {T : BigFppfOver B S hS} (g₁ : T ⟶ (SmallEtale.toOver B S hS X.1).obj V₁)
    (g₂ : T ⟶ (SmallEtale.toOver B S hS X.1).obj V₂)
    (hg : yoneda.map g₁ ≫ V₁.1.hom = yoneda.map g₂ ≫ V₂.1.hom) :
    ∃ (V₀ : SmallEtale B S hS X.1) (p₁ : V₀ ⟶ V₁) (p₂ : V₀ ⟶ V₂)
      (τ : T ⟶ (SmallEtale.toOver B S hS X.1).obj V₀),
      τ ≫ p₁.hom.left = g₁ ∧ τ ≫ p₂.hom.left = g₂ :=
  ⟨SmallEtale.prodObj B S hS X.1 V₁ V₂, SmallEtale.prodFst B S hS X.1 V₁ V₂,
    SmallEtale.prodSnd B S hS X.1 V₁ V₂, V₁.property.rep.lift' g₁ g₂ hg,
    Functor.relativelyRepresentable.lift'_fst _ _ _ _,
    Functor.relativelyRepresentable.lift'_snd _ _ _ _⟩

/-- A morphism from $T$ to an étale chart $V_0$ factors, on a covering sieve of $T$, through affine
étale charts over $V_0$. -/
theorem exists_covering_affineChart_factor {X : AlgebraicSpaces B S hS}
    (V₀ : SmallEtale B S hS X.1) {T : BigFppfOver B S hS}
    (τ : T ⟶ (SmallEtale.toOver B S hS X.1).obj V₀) :
    ∃ R ∈ BigFppfOver.topology B S hS T,
      ∀ ⦃T' : BigFppfOver B S hS⦄ (h : T' ⟶ T), R.arrows h →
        ∃ (Vj : SmallEtale B S hS X.1) (κ : Vj ⟶ V₀)
          (_ : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj Vj))
          (k : T' ⟶ (SmallEtale.toOver B S hS X.1).obj Vj),
          h ≫ τ = k ≫ κ.hom.left := by
  obtain ⟨J, Wm, π, hWaff, hπ, hcov⟩ := BigFppfOver.exists_affine_open_cover B S hS
    ((SmallEtale.toOver B S hS X.1).obj V₀)
  refine ⟨_, (BigFppfOver.topology B S hS).pullback_stable τ hcov, ?_⟩
  intro T' h hmem
  obtain ⟨j, k, hk⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hmem
  have hπj := hπ j
  exact ⟨⟨CostructuredArrow.mk (yoneda.map (π j) ≫ V₀.1.hom),
      etale_comp_of_scheme B S hS (π j) V₀.1.hom inferInstance V₀.property⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk (π j) rfl), hWaff j, k, hk⟩

/-- Let $V_j \to V_1$ and $V_j \to V_2$ be morphisms of affine étale charts. Points of $Y \times_X
V_1$ and $Y \times_X V_2$ which have the same image in $Y$, and whose images in $V_1$ and $V_2$ come
from one point of $V_j$, define the same point of $Z$. -/
private theorem chartPoint_eq_of_factor {X : AlgebraicSpaces B S hS} {Y : Over X}
    (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    {V₁ V₂ Vj : SmallEtale B S hS X.1} (κ₁ : Vj ⟶ V₁) (κ₂ : Vj ⟶ V₂)
    (hVj : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj Vj))
    (hV₁ : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V₁))
    (hV₂ : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V₂))
    (m₁ : hY.pullback V₁.1.hom ⟶ hZ.pullback V₁.1.hom)
    (hm₁ : ((BigFppfOver.toScheme B S hS).map m₁).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V₁).inv ≫
        φ.right.hom.app (op V₁) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V₁).hom)
    (m₂ : hY.pullback V₂.1.hom ⟶ hZ.pullback V₂.1.hom)
    (hm₂ : ((BigFppfOver.toScheme B S hS).map m₂).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V₂).inv ≫
        φ.right.hom.app (op V₂) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V₂).hom)
    {T : BigFppfOver B S hS} (c₁ : T ⟶ hY.pullback V₁.1.hom) (c₂ : T ⟶ hY.pullback V₂.1.hom)
    (k : T ⟶ (SmallEtale.toOver B S hS X.1).obj Vj)
    (h₁ : c₁ ≫ hY.snd V₁.1.hom = k ≫ κ₁.hom.left) (h₂ : c₂ ≫ hY.snd V₂.1.hom = k ≫ κ₂.hom.left)
    (hc : yoneda.map c₁ ≫ hY.fst V₁.1.hom = yoneda.map c₂ ≫ hY.fst V₂.1.hom) :
    yoneda.map c₁ ≫ yoneda.map m₁ ≫ hZ.fst V₁.1.hom =
      yoneda.map c₂ ≫ yoneda.map m₂ ≫ hZ.fst V₂.1.hom := by
  obtain ⟨mj, hmj, -⟩ := exists_chartHom_of_algebraHom B S hS Z hY hZ φ Vj hVj
  have hw : (yoneda.map c₁ ≫ hY.fst V₁.1.hom) ≫ Y.hom.hom = yoneda.map k ≫ Vj.1.hom := by
    rw [Category.assoc, hY.w V₁.1.hom, ← Category.assoc, ← yoneda.map_comp, h₁,
      yoneda.map_comp k _, Category.assoc, ← CostructuredArrow.w κ₁.hom]
  let cj := hY.lift (yoneda.map c₁ ≫ hY.fst V₁.1.hom) k hw
  have hfst : yoneda.map cj ≫ hY.fst Vj.1.hom = yoneda.map c₁ ≫ hY.fst V₁.1.hom :=
    hY.lift_fst _ _ hw
  have hsnd : cj ≫ hY.snd Vj.1.hom = k := hY.lift_snd _ _ hw
  have step {V : SmallEtale B S hS X.1} (κ : Vj ⟶ V) := chartPoint_eq_of_chartMap B S hS Z hY hZ φ κ
    (V := V) (Vj := Vj) (T := T) (cj := cj) (mj := mj) (hmj := hmj)
    (a := ((smallBaseChange B S hS Y.hom hY).map κ).hom.left)
    (ha₁ := smallBaseChange_map_fst B S hS Y.hom hY κ)
    (ha₂ := smallBaseChange_map_snd B S hS Y.hom hY κ)
    (b := ((smallBaseChange B S hS Z.obj.hom hZ).map κ).hom.left)
    (hb₁ := smallBaseChange_map_fst B S hS Z.obj.hom hZ κ)
    (hb₂ := smallBaseChange_map_snd B S hS Z.obj.hom hZ κ)
  exact (step κ₁ hV₁ m₁ hm₁ c₁ hfst (by rw [← Category.assoc, hsnd, h₁])).trans
    (step κ₂ hV₂ m₂ hm₂ c₂ (hfst.trans hc) (by rw [← Category.assoc, hsnd, h₂])).symm

/-- Let $V_1$ and $V_2$ be affine étale charts of $X$.  Points of $Y \times_X V_1$ and
$Y \times_X V_2$ with the same image in $Y$ define the same point of $Z$. -/
theorem chartPoint_eq {X : AlgebraicSpaces B S hS} {Y : Over X}
    (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    {V₁ V₂ : SmallEtale B S hS X.1}
    (hV₁ : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V₁))
    (hV₂ : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V₂))
    (m₁ : hY.pullback V₁.1.hom ⟶ hZ.pullback V₁.1.hom)
    (hm₁ : ((BigFppfOver.toScheme B S hS).map m₁).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V₁).inv ≫
        φ.right.hom.app (op V₁) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V₁).hom)
    (m₂ : hY.pullback V₂.1.hom ⟶ hZ.pullback V₂.1.hom)
    (hm₂ : ((BigFppfOver.toScheme B S hS).map m₂).appTop =
      (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V₂).inv ≫
        φ.right.hom.app (op V₂) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V₂).hom)
    {T : BigFppfOver B S hS} (c₁ : T ⟶ hY.pullback V₁.1.hom) (c₂ : T ⟶ hY.pullback V₂.1.hom)
    (hc : yoneda.map c₁ ≫ hY.fst V₁.1.hom = yoneda.map c₂ ≫ hY.fst V₂.1.hom) :
    yoneda.map c₁ ≫ yoneda.map m₁ ≫ hZ.fst V₁.1.hom =
      yoneda.map c₂ ≫ yoneda.map m₂ ≫ hZ.fst V₂.1.hom := by
  have hcond : yoneda.map (c₁ ≫ hY.snd V₁.1.hom) ≫ V₁.1.hom =
      yoneda.map (c₂ ≫ hY.snd V₂.1.hom) ≫ V₂.1.hom := by
    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc,
      ← hY.w V₁.1.hom, ← hY.w V₂.1.hom, ← Category.assoc, ← Category.assoc, hc]
  obtain ⟨V₀, p₁, p₂, τ, hτ₁, hτ₂⟩ := exists_chart_pair_factor B S hS V₁ V₂ _ _ hcond
  obtain ⟨R, hR, hfac⟩ := exists_covering_affineChart_factor B S hS V₀ τ
  have hZt : Presieve.IsSheaf (BigFppfOver.topology B S hS) Z.obj.left.1 :=
    (isSheaf_iff_isSheaf_of_type _ _).mp Z.obj.left.property.isSheaf
  refine yonedaEquiv.injective ((hZt _ hR).isSeparatedFor.ext fun T' h hmem ↦ ?_)
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
  refine congrArg _ ?_
  obtain ⟨Vj, κ, hVj, k, hk⟩ := hfac h hmem
  have hbase {V : SmallEtale B S hS X.1} (p : V₀ ⟶ V) (c : T ⟶ hY.pullback V.1.hom)
      (hτ : τ ≫ p.hom.left = c ≫ hY.snd V.1.hom) :
      (h ≫ c) ≫ hY.snd V.1.hom = k ≫ (κ ≫ p).hom.left := by
    rw [show (κ ≫ p).hom.left = κ.hom.left ≫ p.hom.left from rfl, Category.assoc, ← hτ,
      ← Category.assoc h τ _, hk, Category.assoc]
  have key := chartPoint_eq_of_factor B S hS Z hY hZ φ (κ ≫ p₁) (κ ≫ p₂) hVj hV₁ hV₂ m₁ hm₁ m₂ hm₂
    (h ≫ c₁) (h ≫ c₂) k (hbase p₁ c₁ hτ₁) (hbase p₂ c₂ hτ₂) (by
      rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hc])
  rwa [yoneda.map_comp h c₁, yoneda.map_comp h c₂, Category.assoc, Category.assoc] at key

end AlgebraicGeometry.Space
