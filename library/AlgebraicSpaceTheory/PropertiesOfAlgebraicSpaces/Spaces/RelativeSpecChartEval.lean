/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecChartEval.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraHomPoints

/-!
# The values of a morphism of algebras into a direct image

Let $X$ be an algebraic space, $\mathcal A$ a sheaf of algebras on $X$ and $x \colon T \to X$ a
scheme over $X$. If $x$ factors through an étale chart $V$ as $v \colon T \to V$, a morphism $\alpha
\colon \mathcal A \to x_*\mathcal O_T$ defines a ring map $\mathcal A(V) \to \Gamma(T)$.

## Main definitions

* `AlgebraicGeometry.Space.pointSectionsIso`: the isomorphism $(x_*\mathcal O_T)(V) \cong \Gamma(T
  \times_X V)$.
* `AlgebraicGeometry.Space.chartEval`: the ring map $\mathcal A(V) \to \Gamma(T)$.

## Main results

* `AlgebraicGeometry.Space.chartEval_compPushforwardAlgebraMap`: it is natural in $T$.
* `AlgebraicGeometry.Space.map_comp_chartEval`: it is natural in $V$.
* `AlgebraicGeometry.Space.chartEval_algebraMap`: on $\mathcal O(V)$ it is the pullback along $v$.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X : AlgebraicSpaces B S hS}

/-- The morphism $x \colon T \to X$ from a scheme to an algebraic space is representable. -/
theorem relativelyRepresentable_specPointOver (T : BigFppfOver B S hS) (x : X.1.obj (op T)) :
    yoneda.relativelyRepresentable (specPointOver B S hS T x).hom.hom :=
  (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X.1)).1
    X.2.diagonal_representable _

/-- The section $T \to T \times_X V$ defined by $v \colon T \to V$ over $X$. -/
def chartGraph (V : SmallEtale B S hS X.1) {T : BigFppfOver B S hS} (v : T ⟶ V.obj.left)
    (x : X.1.obj (op T)) (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom) :
    T ⟶ (relativelyRepresentable_specPointOver B S hS T x).pullback V.obj.hom :=
  (relativelyRepresentable_specPointOver B S hS T x).lift (𝟙 _) v (by
    rw [Category.id_comp]
    exact hxv)

/-- The composite of the section with the projection to $T$ is the identity. -/
@[reassoc (attr := simp)]
theorem chartGraph_fst (V : SmallEtale B S hS X.1) {T : BigFppfOver B S hS} (v : T ⟶ V.obj.left)
    (x : X.1.obj (op T)) (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom) :
    yoneda.map (chartGraph B S hS V v x hxv) ≫
        (relativelyRepresentable_specPointOver B S hS T x).fst V.obj.hom = 𝟙 _ :=
  Functor.relativelyRepresentable.lift_fst _ _ _ _

/-- The composite of the section with the projection to $V$ is $v$. -/
@[reassoc (attr := simp)]
theorem chartGraph_snd (V : SmallEtale B S hS X.1) {T : BigFppfOver B S hS} (v : T ⟶ V.obj.left)
    (x : X.1.obj (op T)) (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom) :
    chartGraph B S hS V v x hxv ≫ (relativelyRepresentable_specPointOver B S hS T x).snd V.obj.hom =
      v :=
  Functor.relativelyRepresentable.lift_snd _ _ _ _

/-- The pullback of global functions along a composite is the composite of the pullbacks. -/
theorem appTop_map_comp_appTop_map {T₁ T₂ T₃ : BigFppfOver B S hS} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    ((BigFppfOver.toScheme B S hS).map g).appTop ≫ ((BigFppfOver.toScheme B S hS).map f).appTop =
      ((BigFppfOver.toScheme B S hS).map (f ≫ g)).appTop := by
  rw [Functor.map_comp, Scheme.Hom.comp_appTop]

/-- The composite of $\alpha$ with a map of direct images, on the sections over a chart. -/
theorem compPushforwardAlgebraMap_right_app {A : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    {P Q : Over X} (α : A ⟶ pushforwardAlgebra B S hS P) (f : Q ⟶ P)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    (compPushforwardAlgebraMap B S hS α f).right.hom.app U =
      α.right.hom.app U ≫ (pushforwardRingMap B S hS f).hom.app U :=
  rfl

/-- The isomorphism $(x_*\mathcal O_T)(V) \cong \Gamma(T \times_X V)$ for an étale chart $V$. -/
def pointSectionsIso (T : BigFppfOver B S hS) (x : X.1.obj (op T)) (V : SmallEtale B S hS X.1) :
    (pushforwardAlgebra B S hS (specPointOver B S hS T x)).right.obj.obj (op V) ≅
      Γ((BigFppfOver.toScheme B S hS).obj
        ((relativelyRepresentable_specPointOver B S hS T x).pullback V.obj.hom), ⊤) :=
  pushforwardAlgebraSectionsIso B S hS (specPointOver B S hS T x)
    (relativelyRepresentable_specPointOver B S hS T x) V

/-- For $g \colon T' \to T$, the map of the direct images on sections over $V$ is the pullback of
functions along $T' \times_X V \to T \times_X V$. -/
theorem pointSectionsIso_inv_comp_pushforwardRingMap {T T' : BigFppfOver B S hS} (g : T' ⟶ T)
    (x : X.1.obj (op T)) (V : SmallEtale B S hS X.1) :
    (pushforwardRingMap B S hS (specPointOverMap B S hS g x)).hom.app (op V) ≫
        (pointSectionsIso B S hS T' (X.1.map g.op x) V).hom =
      (pointSectionsIso B S hS T x V).hom ≫
        ((BigFppfOver.toScheme B S hS).map
          (smallBaseChangeOverMap B S hS (specPointOverMap B S hS g x)
            (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x))
            (relativelyRepresentable_specPointOver B S hS T x) V)).appTop :=
  (Iso.inv_comp_eq _).1 (pushforwardRingMap_app_eq B S hS (specPointOverMap B S hS g x)
    (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x))
    (relativelyRepresentable_specPointOver B S hS T x) V)

/-- The same formula, followed by a morphism $h$. -/
theorem pointSectionsIso_inv_comp_pushforwardRingMap_assoc {T T' : BigFppfOver B S hS}
    (g : T' ⟶ T) (x : X.1.obj (op T)) (V : SmallEtale B S hS X.1) {Z : CommRingCat.{u}}
    (h : Γ((BigFppfOver.toScheme B S hS).obj
        ((relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x)).pullback V.obj.hom),
          ⊤) ⟶ Z) :
    (pushforwardRingMap B S hS (specPointOverMap B S hS g x)).hom.app (op V) ≫
        (pointSectionsIso B S hS T' (X.1.map g.op x) V).hom ≫ h =
      (pointSectionsIso B S hS T x V).hom ≫
        ((BigFppfOver.toScheme B S hS).map
          (smallBaseChangeOverMap B S hS (specPointOverMap B S hS g x)
            (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x))
            (relativelyRepresentable_specPointOver B S hS T x) V)).appTop ≫ h := by
  rw [← Category.assoc, pointSectionsIso_inv_comp_pushforwardRingMap, Category.assoc]

/-- For $k \colon V_1 \to V_2$, the restriction map of $x_*\mathcal O_T$ is the pullback of
functions along $T \times_X V_1 \to T \times_X V_2$. -/
theorem map_comp_pointSectionsIso {T : BigFppfOver B S hS} (x : X.1.obj (op T))
    {V₁ V₂ : SmallEtale B S hS X.1} (k : V₁ ⟶ V₂)
    (a : (relativelyRepresentable_specPointOver B S hS T x).pullback V₁.obj.hom ⟶
      (relativelyRepresentable_specPointOver B S hS T x).pullback V₂.obj.hom)
    (ha₁ : yoneda.map a ≫ (relativelyRepresentable_specPointOver B S hS T x).fst V₂.obj.hom =
      (relativelyRepresentable_specPointOver B S hS T x).fst V₁.obj.hom)
    (ha₂ : a ≫ (relativelyRepresentable_specPointOver B S hS T x).snd V₂.obj.hom =
      (relativelyRepresentable_specPointOver B S hS T x).snd V₁.obj.hom ≫ k.hom.left) :
    (pushforwardAlgebra B S hS (specPointOver B S hS T x)).right.obj.map k.op ≫
        (pointSectionsIso B S hS T x V₁).hom =
      (pointSectionsIso B S hS T x V₂).hom ≫ ((BigFppfOver.toScheme B S hS).map a).appTop :=
  pushforwardAlgebraSectionsIso_naturality B S hS (specPointOver B S hS T x)
    (relativelyRepresentable_specPointOver B S hS T x) k a ha₁ ha₂

/-- The same formula, followed by a morphism $h$. -/
theorem map_comp_pointSectionsIso_assoc {T : BigFppfOver B S hS} (x : X.1.obj (op T))
    {V₁ V₂ : SmallEtale B S hS X.1} (k : V₁ ⟶ V₂)
    (a : (relativelyRepresentable_specPointOver B S hS T x).pullback V₁.obj.hom ⟶
      (relativelyRepresentable_specPointOver B S hS T x).pullback V₂.obj.hom)
    (ha₁ : yoneda.map a ≫ (relativelyRepresentable_specPointOver B S hS T x).fst V₂.obj.hom =
      (relativelyRepresentable_specPointOver B S hS T x).fst V₁.obj.hom)
    (ha₂ : a ≫ (relativelyRepresentable_specPointOver B S hS T x).snd V₂.obj.hom =
      (relativelyRepresentable_specPointOver B S hS T x).snd V₁.obj.hom ≫ k.hom.left)
    {Z : CommRingCat.{u}}
    (h : Γ((BigFppfOver.toScheme B S hS).obj
        ((relativelyRepresentable_specPointOver B S hS T x).pullback V₁.obj.hom), ⊤) ⟶ Z) :
    (pushforwardAlgebra B S hS (specPointOver B S hS T x)).right.obj.map k.op ≫
        (pointSectionsIso B S hS T x V₁).hom ≫ h =
      (pointSectionsIso B S hS T x V₂).hom ≫ ((BigFppfOver.toScheme B S hS).map a).appTop ≫ h := by
  rw [← Category.assoc, map_comp_pointSectionsIso B S hS x k a ha₁ ha₂, Category.assoc]

/-- The structure map $\mathcal O(V) \to (x_*\mathcal O_T)(V)$ is the pullback of functions along $T
\times_X V \to V$. -/
theorem fSharp_app_comp_pointSectionsIso (T : BigFppfOver B S hS) (x : X.1.obj (op T))
    (V : SmallEtale B S hS X.1) :
    (smallEtaleRingedToposHom B S hS (specPointOver B S hS T x).hom).fSharp.hom.app (op V) ≫
        (pointSectionsIso B S hS T x V).hom =
      ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_specPointOver B S hS T x).snd V.obj.hom)).appTop :=
  fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS (specPointOver B S hS T x)
    (relativelyRepresentable_specPointOver B S hS T x) V

variable (A : AlgebraSheaf.{u, u} B S hS X.1 X.2)

/-- The ring map $\mathcal A(V) \to \Gamma(T)$ defined by $\alpha \colon \mathcal A \to x_*\mathcal
O_T$ and $v \colon T \to V$ over $X$. -/
def chartEval (V : SmallEtale B S hS X.1) {T : BigFppfOver B S hS} (v : T ⟶ V.obj.left)
    (x : X.1.obj (op T)) (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom)
    (α : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)) :
    A.right.obj.obj (op V) ⟶ Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  α.right.hom.app (op V) ≫ (pointSectionsIso B S hS T x V).hom ≫
    ((BigFppfOver.toScheme B S hS).map (chartGraph B S hS V v x hxv)).appTop

variable {A}

/-- The ring map $\mathcal A(V) \to \Gamma(T)$ is natural in $T$. -/
theorem chartEval_compPushforwardAlgebraMap (V : SmallEtale B S hS X.1)
    {T T' : BigFppfOver B S hS} (g : T' ⟶ T) (v : T ⟶ V.obj.left) (x : X.1.obj (op T))
    (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom)
    (hxv' : yonedaEquiv.symm (X.1.map g.op x) = yoneda.map (g ≫ v) ≫ V.obj.hom)
    (α : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)) :
    chartEval B S hS A V (g ≫ v) (X.1.map g.op x) hxv'
        (compPushforwardAlgebraMap B S hS α (specPointOverMap B S hS g x)) =
      chartEval B S hS A V v x hxv α ≫ ((BigFppfOver.toScheme B S hS).map g).appTop := by
  have hgr : chartGraph B S hS V (g ≫ v) (X.1.map g.op x) hxv' ≫
      smallBaseChangeOverMap B S hS (specPointOverMap B S hS g x)
        (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x))
        (relativelyRepresentable_specPointOver B S hS T x) V =
        g ≫ chartGraph B S hS V v x hxv := by
    refine (relativelyRepresentable_specPointOver B S hS T x).hom_ext ?_ ?_
    · have hf : yoneda.map (smallBaseChangeOverMap B S hS (specPointOverMap B S hS g x)
          (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x))
          (relativelyRepresentable_specPointOver B S hS T x) V) ≫
          (relativelyRepresentable_specPointOver B S hS T x).fst V.obj.hom =
            (relativelyRepresentable_specPointOver B S hS T' (X.1.map g.op x)).fst V.obj.hom ≫
              (specPointOverMap B S hS g x).left.hom :=
        Functor.relativelyRepresentable.lift_fst _ _ _ _
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, chartGraph_fst,
        Category.comp_id, hf, ← Category.assoc, chartGraph_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, Category.assoc, chartGraph_snd, smallBaseChangeOverMap_snd,
        chartGraph_snd]
  unfold chartEval
  rw [compPushforwardAlgebraMap_right_app, Category.assoc, Category.assoc, Category.assoc,
    pointSectionsIso_inv_comp_pushforwardRingMap_assoc, appTop_map_comp_appTop_map,
    appTop_map_comp_appTop_map, hgr]

/-- The ring map $\mathcal A(V) \to \Gamma(T)$ is natural in $V$. -/
theorem map_comp_chartEval {V₁ V₂ : SmallEtale B S hS X.1} (k : V₁ ⟶ V₂)
    {T : BigFppfOver B S hS} (v₁ : T ⟶ V₁.obj.left) (x : X.1.obj (op T))
    (h₁ : yonedaEquiv.symm x = yoneda.map v₁ ≫ V₁.obj.hom)
    (h₂ : yonedaEquiv.symm x = yoneda.map (v₁ ≫ k.hom.left) ≫ V₂.obj.hom)
    (α : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)) :
    A.right.obj.map k.op ≫ chartEval B S hS A V₁ v₁ x h₁ α =
      chartEval B S hS A V₂ (v₁ ≫ k.hom.left) x h₂ α := by
  have hcond : (relativelyRepresentable_specPointOver B S hS T x).fst V₁.obj.hom ≫
      (specPointOver B S hS T x).hom.hom =
      yoneda.map ((relativelyRepresentable_specPointOver B S hS T x).snd V₁.obj.hom ≫ k.hom.left) ≫
        V₂.obj.hom := by
    refine ((relativelyRepresentable_specPointOver B S hS T x).isPullback V₁.obj.hom).w.trans ?_
    rw [Functor.map_comp, Category.assoc, CostructuredArrow.w k.hom]
  have hgr : chartGraph B S hS V₁ v₁ x h₁ ≫
      (relativelyRepresentable_specPointOver B S hS T x).lift _ _ hcond =
        chartGraph B S hS V₂ (v₁ ≫ k.hom.left) x h₂ := by
    refine (relativelyRepresentable_specPointOver B S hS T x).hom_ext ?_ ?_
    · rw [Functor.map_comp, Category.assoc, Functor.relativelyRepresentable.lift_fst,
        chartGraph_fst, chartGraph_fst]
    · rw [Category.assoc, Functor.relativelyRepresentable.lift_snd, ← Category.assoc,
        chartGraph_snd, chartGraph_snd]
  unfold chartEval
  rw [← Category.assoc, α.right.hom.naturality k.op, Category.assoc,
    map_comp_pointSectionsIso_assoc B S hS x k
      ((relativelyRepresentable_specPointOver B S hS T x).lift _ _ hcond)
      (Functor.relativelyRepresentable.lift_fst _ _ _ _)
      (Functor.relativelyRepresentable.lift_snd _ _ _ _),
    appTop_map_comp_appTop_map, hgr]

/-- The composite $\mathcal O(V) \to \mathcal A(V) \to \Gamma(T)$ is the pullback along $v$. -/
theorem chartEval_algebraMap (V : SmallEtale B S hS X.1) {T : BigFppfOver B S hS}
    (v : T ⟶ V.obj.left) (x : X.1.obj (op T))
    (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom)
    (α : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x))
    (r : (structureSheaf B S hS X.1 X.2).obj.obj (op V)) :
    chartEval B S hS A V v x hxv α (A.algebraMap (op V) r) =
      ((BigFppfOver.toScheme B S hS).map v).appTop r := by
  have hα : α.right.hom.app (op V) (A.algebraMap (op V) r) =
      (smallEtaleRingedToposHom B S hS (specPointOver B S hS T x).hom).fSharp.hom.app (op V) r :=
    α.comm (op V) r
  have e : (smallEtaleRingedToposHom B S hS (specPointOver B S hS T x).hom).fSharp.hom.app (op V) ≫
      (pointSectionsIso B S hS T x V).hom ≫
      ((BigFppfOver.toScheme B S hS).map (chartGraph B S hS V v x hxv)).appTop =
        ((BigFppfOver.toScheme B S hS).map v).appTop := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t ↦ t ≫ ((BigFppfOver.toScheme B S hS).map
      (chartGraph B S hS V v x hxv)).appTop)
        (fSharp_app_comp_pointSectionsIso B S hS T x V)).trans ?_
    refine (appTop_map_comp_appTop_map B S hS _ _).trans ?_
    rw [chartGraph_snd]
  unfold chartEval
  rw [ConcreteCategory.comp_apply, hα]
  exact ConcreteCategory.congr_hom e r

end AlgebraicGeometry.Space
