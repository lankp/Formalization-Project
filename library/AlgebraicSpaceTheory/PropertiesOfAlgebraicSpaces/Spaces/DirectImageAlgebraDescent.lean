/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointPushforwardAlgebraDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas

/-!
# Descent of morphisms of algebras into a direct image along fppf coverings

Let $P$ and $Q_i$ be algebraic spaces representable over $X$, with morphisms $Q_i \to P$ which
become an fppf covering after base change to each étale chart of $X$. For a sheaf of algebras
$\mathcal A$ on $X$, the morphisms from $\mathcal A$ to the direct image of $\mathcal O_P$ are the
compatible families of morphisms to the direct images of $\mathcal O_{Q_i}$.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraMapsCompatible`: the compatible families.
* `AlgebraicGeometry.Space.descPushforwardAlgebra`: the morphism defined by a compatible family.

## Main results

* `AlgebraicGeometry.Space.existsUnique_pushforwardAlgebra_lift_of_covering`: existence and
  uniqueness of this morphism.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (yonedaSpace)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X : AlgebraicSpaces B S hS}

/-- If the map $\varphi \colon A \to B$ of rings corresponds to $\psi \colon A' \to B'$ under
isomorphisms $e \colon A \cong A'$ and $e' \colon B \cong B'$, then
$e'(\varphi(a)) = \psi(e(a))$. -/
private theorem hom_apply_eq_of_inv_comp_comp_hom_eq {A A' R R' : CommRingCat.{u}} (e : A ≅ A')
    (e' : R ≅ R') (φ : A ⟶ R) (ψ : A' ⟶ R') (h : e.inv ≫ φ ≫ e'.hom = ψ) (a : A) :
    e'.hom (φ a) = ψ (e.hom a) := by
  subst h
  simp

/-- For a morphism $f \colon Y \to Z$ over $X$ and an étale chart $V$, the map of the direct images
on sections over $V$ is the pullback of functions along $Y \times_X V \to Z \times_X V$. -/
theorem pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app {Y Z : Over X} (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1)
    (b : (pushforwardAlgebra B S hS Z).right.obj.obj (op V)) :
    (pushforwardAlgebraSectionsIso B S hS Y hY V).hom
        ((pushforwardRingMap B S hS f).hom.app (op V) b) =
      ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS f hY hZ V)).appTop
        ((pushforwardAlgebraSectionsIso B S hS Z hZ V).hom b) :=
  hom_apply_eq_of_inv_comp_comp_hom_eq _ _ _ _ (pushforwardRingMap_app_eq B S hS f hY hZ V) b

/-! ### Sections over an étale chart -/

section Chart

variable {P : Over X} (hP : yoneda.relativelyRepresentable P.hom.hom)
  {I : Type*} {Q : I → Over X} (hQ : ∀ i, yoneda.relativelyRepresentable (Q i).hom.hom)
  (ι : ∀ i, Q i ⟶ P)

/-- The family of the morphisms $Q_i \times_X V \to P \times_X V$ for an étale chart $V$. -/
abbrev chartPresieve (V : SmallEtale B S hS X.1) : Presieve (hP.pullback V.obj.hom) :=
  Presieve.ofArrows (fun i ↦ (hQ i).pullback V.obj.hom)
    (fun i ↦ smallBaseChangeOverMap B S hS (ι i) (hQ i) hP V)

/-- A family of sections $b_i$ over $V$ of the direct images of $\mathcal O_{Q_i}$ is compatible if
$b_i$ and $b_j$ have equal pullbacks to every scheme over $Q_i \times_P Q_j$. -/
def SectionsCompatible (V : SmallEtale B S hS X.1)
    (b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V)) : Prop :=
  ∀ i j (W : BigFppfOver B S hS) (z : yonedaSpace B S hS W ⟶ X) (p : Over.mk z ⟶ Q i)
    (q : Over.mk z ⟶ Q j), p ≫ ι i = q ≫ ι j →
    (pushforwardRingMap B S hS p).hom.app (op V) (b i) =
      (pushforwardRingMap B S hS q).hom.app (op V) (b j)

/-- The condition of `SectionsCompatible` for an algebraic space over $X$ equal to a scheme over
$X$. -/
private theorem SectionsCompatible.pushforwardRingMap_app_eq {V : SmallEtale B S hS X.1}
    {b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V)}
    (hb : SectionsCompatible B S hS ι V b) {i j : I} {W : BigFppfOver B S hS}
    {z : yonedaSpace B S hS W ⟶ X} {Z : Over X} (e : Z = Over.mk z) (p : Z ⟶ Q i) (q : Z ⟶ Q j)
    (h : p ≫ ι i = q ≫ ι j) :
    (pushforwardRingMap B S hS p).hom.app (op V) (b i) =
      (pushforwardRingMap B S hS q).hom.app (op V) (b j) := by
  subst e
  exact hb i j W z p q h

/-- The presheaf of global functions on the big fppf site. -/
abbrev bigFppfGlobalFunctions : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat

/-- A scheme $W$ over an étale chart $V$ of $X$, as an algebraic space over $X$. -/
private def overOfChart {V : SmallEtale B S hS X.1} {W : BigFppfOver B S hS} (v : W ⟶ V.obj.left) :
    Over X :=
  Over.mk (ObjectProperty.homMk (yoneda.map v ≫ V.obj.hom) : yonedaSpace B S hS W ⟶ X)

/-- The morphism $W \to Q$ over $X$ defined by a morphism $W \to Q \times_X V$ over $V$. -/
private def overOfChartHom {V : SmallEtale B S hS X.1} {W : BigFppfOver B S hS}
    {v : W ⟶ V.obj.left} {Q : Over X} (hQ : yoneda.relativelyRepresentable Q.hom.hom)
    (m : W ⟶ hQ.pullback V.obj.hom) (hm : m ≫ hQ.snd V.obj.hom = v) : overOfChart B S hS v ⟶ Q :=
  Over.homMk (ObjectProperty.homMk (yoneda.map m ≫ hQ.fst V.obj.hom)) (ObjectProperty.hom_ext _ (by
    change (yoneda.map m ≫ hQ.fst V.obj.hom) ≫ Q.hom.hom = yoneda.map v ≫ V.obj.hom
    rw [Category.assoc, hQ.w, ← Category.assoc, ← Functor.map_comp, hm]))

/-- There is a section $W \to W \times_X V$ whose composite with the morphism
$W \times_X V \to Q \times_X V$ defined by $m \colon W \to Q \times_X V$ is $m$. -/
private theorem exists_comp_smallBaseChangeOverMap_eq {V : SmallEtale B S hS X.1}
    {W : BigFppfOver B S hS} (v : W ⟶ V.obj.left)
    (hZ : yoneda.relativelyRepresentable (overOfChart B S hS v).hom.hom) :
    ∃ sec : W ⟶ hZ.pullback V.obj.hom, ∀ {Q : Over X}
      (hQ : yoneda.relativelyRepresentable Q.hom.hom) (m : W ⟶ hQ.pullback V.obj.hom)
      (hm : m ≫ hQ.snd V.obj.hom = v),
      sec ≫ smallBaseChangeOverMap B S hS (overOfChartHom B S hS hQ m hm) hZ hQ V = m := by
  refine ⟨hZ.lift (𝟙 _) v (Category.id_comp _), fun hQ m hm ↦ hQ.hom_ext ?_ ?_⟩
  · rw [Functor.map_comp, Category.assoc, yoneda_map_smallBaseChangeOverMap_fst]
    exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (overOfChartHom B S hS hQ m hm).left.hom) (hZ.lift_fst _ _ _)).trans
        (Category.id_comp _))
  · rw [Category.assoc, smallBaseChangeOverMap_snd]
    exact (hZ.lift_snd _ _ _).trans hm.symm

/-- If sections over $V$ of the direct images of $\mathcal O_{Q_1}$ and $\mathcal O_{Q_2}$ have the
same image for morphisms $Z \to Q_1$ and $Z \to Q_2$ over $X$, then the functions on
$Q_1 \times_X V$ and $Q_2 \times_X V$ have the same pullback to $Z \times_X V$. -/
private theorem appTop_smallBaseChangeOverMap_eq {Z Q₁ Q₂ : Over X} (p : Z ⟶ Q₁) (q : Z ⟶ Q₂)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom)
    (h₁ : yoneda.relativelyRepresentable Q₁.hom.hom)
    (h₂ : yoneda.relativelyRepresentable Q₂.hom.hom) (V : SmallEtale B S hS X.1)
    (b₁ : (pushforwardAlgebra B S hS Q₁).right.obj.obj (op V))
    (b₂ : (pushforwardAlgebra B S hS Q₂).right.obj.obj (op V))
    (h : (pushforwardRingMap B S hS p).hom.app (op V) b₁ =
      (pushforwardRingMap B S hS q).hom.app (op V) b₂) :
    ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS p hZ h₁ V)).appTop
        ((pushforwardAlgebraSectionsIso B S hS Q₁ h₁ V).hom b₁) =
      ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS q hZ h₂ V)).appTop
        ((pushforwardAlgebraSectionsIso B S hS Q₂ h₂ V).hom b₂) := by
  rw [← pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app B S hS p hZ h₁,
    ← pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app B S hS q hZ h₂, h]

/-- Functions with the same pullback along $s_1 \colon Z \to U_1$ and $s_2 \colon Z \to U_2$ have
the same pullback along $s_1 \circ s = m_1$ and $s_2 \circ s = m_2$. -/
private theorem appTop_eq_of_toScheme_comp_eq {W Z U₁ U₂ : BigFppfOver B S hS} {s : W ⟶ Z}
    {s₁ : Z ⟶ U₁} {s₂ : Z ⟶ U₂} {m₁ : W ⟶ U₁} {m₂ : W ⟶ U₂} (h₁ : s ≫ s₁ = m₁) (h₂ : s ≫ s₂ = m₂)
    (x₁ : Γ((BigFppfOver.toScheme B S hS).obj U₁, ⊤))
    (x₂ : Γ((BigFppfOver.toScheme B S hS).obj U₂, ⊤))
    (h : ((BigFppfOver.toScheme B S hS).map s₁).appTop x₁ =
      ((BigFppfOver.toScheme B S hS).map s₂).appTop x₂) :
    ((BigFppfOver.toScheme B S hS).map m₁).appTop x₁ =
      ((BigFppfOver.toScheme B S hS).map m₂).appTop x₂ := by
  subst h₁ h₂
  simp only [Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h]

/-- For a compatible family of sections $b_i$ over $V$, the functions on $Q_i \times_X V$ and
$Q_j \times_X V$ have the same pullbacks along morphisms $m$ and $m'$ from a scheme $W$ over $V$
with the same composite to $P \times_X V$. -/
private theorem SectionsCompatible.appTop_eq {V : SmallEtale B S hS X.1}
    {b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V)}
    (hb : SectionsCompatible B S hS ι V b) {i j : I} {W : BigFppfOver B S hS}
    {v : W ⟶ V.obj.left} {m : W ⟶ (hQ i).pullback V.obj.hom} {m' : W ⟶ (hQ j).pullback V.obj.hom}
    (hv : m ≫ (hQ i).snd V.obj.hom = v) (hv' : m' ≫ (hQ j).snd V.obj.hom = v)
    (hm : m ≫ smallBaseChangeOverMap B S hS (ι i) (hQ i) hP V =
      m' ≫ smallBaseChangeOverMap B S hS (ι j) (hQ j) hP V) :
    ((BigFppfOver.toScheme B S hS).map m).appTop
        ((pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V).hom (b i)) =
      ((BigFppfOver.toScheme B S hS).map m').appTop
        ((pushforwardAlgebraSectionsIso B S hS (Q j) (hQ j) V).hom (b j)) := by
  have h : overOfChartHom B S hS (hQ i) m hv ≫ ι i = overOfChartHom B S hS (hQ j) m' hv' ≫ ι j := by
    refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_)
    change (yoneda.map m ≫ (hQ i).fst V.obj.hom) ≫ (ι i).left.hom =
      (yoneda.map m' ≫ (hQ j).fst V.obj.hom) ≫ (ι j).left.hom
    rw [Category.assoc, Category.assoc,
      ← yoneda_map_smallBaseChangeOverMap_fst B S hS (ι i) (hQ i) hP V,
      ← yoneda_map_smallBaseChangeOverMap_fst B S hS (ι j) (hQ j) hP V,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hm]
  have hZ : yoneda.relativelyRepresentable (overOfChart B S hS v).hom.hom :=
    relativelyRepresentable_of_isAlgebraicSpace B S hS X.2 _
  obtain ⟨s, hs⟩ := exists_comp_smallBaseChangeOverMap_eq B S hS v hZ
  have h' := hb.pushforwardRingMap_app_eq B S hS ι (Z := overOfChart B S hS v)
    (z := ObjectProperty.homMk (yoneda.map v ≫ V.obj.hom)) rfl _ _ h
  exact appTop_eq_of_toScheme_comp_eq B S hS (hs (hQ i) m hv) (hs (hQ j) m' hv') _ _
    (appTop_smallBaseChangeOverMap_eq B S hS _ _ hZ (hQ i) (hQ j) V (b i) (b j) h')

/-- A compatible family of sections over an étale chart $V$ is a compatible family of functions on
the schemes $Q_i \times_X V$. -/
theorem arrowsCompatible_of_sectionsCompatible (V : SmallEtale B S hS X.1)
    (b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V))
    (hb : SectionsCompatible B S hS ι V b) :
    Presieve.Arrows.Compatible (bigFppfGlobalFunctions B S hS)
      (fun i ↦ smallBaseChangeOverMap B S hS (ι i) (hQ i) hP V)
      (fun i ↦ (pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V).hom (b i)) := by
  intro i j W m m' hm
  have hv : m' ≫ (hQ j).snd V.obj.hom = m ≫ (hQ i).snd V.obj.hom := by
    rw [← smallBaseChangeOverMap_snd B S hS (ι j) (hQ j) hP V, ← Category.assoc, ← hm,
      Category.assoc, smallBaseChangeOverMap_snd]
  exact hb.appTop_eq B S hS hP hQ ι rfl hv hm

variable (V : SmallEtale B S hS X.1)
  (hcov : Sieve.generate (chartPresieve B S hS hP hQ ι V) ∈
    BigFppfOver.topology B S hS (hP.pullback V.obj.hom))
include hcov

/-- The global functions satisfy the sheaf condition for the covering by the $Q_i \times_X V$. -/
theorem isSheafFor_chartPresieve :
    (chartPresieve B S hS hP hQ ι V).IsSheafFor (bigFppfGlobalFunctions B S hS) :=
  (Presieve.isSheafFor_iff_generate _).2
    (isSheaf_gammaBigFppfOver B S hS _ hcov)

/-- Two sections over $V$ of the direct image of $\mathcal O_P$ with equal images in the direct
images of all $\mathcal O_{Q_i}$ are equal. -/
theorem pushforwardRingMap_app_injective_of_covering
    {a a' : (pushforwardAlgebra B S hS P).right.obj.obj (op V)}
    (h : ∀ i, (pushforwardRingMap B S hS (ι i)).hom.app (op V) a =
      (pushforwardRingMap B S hS (ι i)).hom.app (op V) a') :
    a = a' := by
  let e := pushforwardAlgebraSectionsIso B S hS P hP V
  obtain ⟨t, -, ht⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (isSheafFor_chartPresieve B S hS hP hQ ι V hcov)
    (fun i ↦ (bigFppfGlobalFunctions B S hS).map
      (smallBaseChangeOverMap B S hS (ι i) (hQ i) hP V).op (e.hom a))
    (fun i j W gi gj hg ↦ by
      have := congrArg (fun k ↦ (bigFppfGlobalFunctions B S hS).map (Quiver.Hom.op k)
        ((pushforwardAlgebraSectionsIso B S hS P hP V).hom a)) hg
      simp only at this
      exact this)
  have h₁ := ht (e.hom a) fun _ ↦ rfl
  have h₂ := ht (e.hom a') fun i ↦ by
    have := congrArg (pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V).hom (h i)
    rw [pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app B S hS (ι i) (hQ i) hP,
      pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app B S hS (ι i) (hQ i) hP] at this
    exact this.symm
  rw [← Iso.hom_inv_id_apply e a, ← Iso.hom_inv_id_apply e a', h₁, h₂]

/-- A compatible family of sections over $V$ comes from a section of the direct image of $\mathcal
O_P$. -/
theorem exists_pushforwardRingMap_app_of_covering
    (b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V))
    (hb : SectionsCompatible B S hS ι V b) :
    ∃ a : (pushforwardAlgebra B S hS P).right.obj.obj (op V),
      ∀ i, (pushforwardRingMap B S hS (ι i)).hom.app (op V) a = b i := by
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (isSheafFor_chartPresieve B S hS hP hQ ι V hcov) _
    (arrowsCompatible_of_sectionsCompatible B S hS hP hQ ι V b hb)
  let t' : Γ(chartScheme ((smallBaseChange B S hS P.hom hP).obj V), ⊤) := t
  refine ⟨(pushforwardAlgebraSectionsIso B S hS P hP V).inv t', fun i ↦ ?_⟩
  rw [← Iso.hom_inv_id_apply (pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V) (b i),
    ← Iso.hom_inv_id_apply (pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V)
      ((pushforwardRingMap B S hS (ι i)).hom.app (op V)
        ((pushforwardAlgebraSectionsIso B S hS P hP V).inv t')),
    pushforwardAlgebraSectionsIso_hom_pushforwardRingMap_app B S hS (ι i) (hQ i) hP,
    Iso.inv_hom_id_apply]
  exact congrArg (pushforwardAlgebraSectionsIso B S hS (Q i) (hQ i) V).inv (ht i)

end Chart

/-! ### Morphisms of algebras -/

section Algebra

variable {P : Over X} (hP : yoneda.relativelyRepresentable P.hom.hom)
  {I : Type*} {Q : I → Over X} (hQ : ∀ i, yoneda.relativelyRepresentable (Q i).hom.hom)
  (ι : ∀ i, Q i ⟶ P)
  (hcov : ∀ V : SmallEtale B S hS X.1, Sieve.generate (chartPresieve B S hS hP hQ ι V) ∈
    BigFppfOver.topology B S hS (hP.pullback V.obj.hom))
  {A : AlgebraSheaf.{u, u} B S hS X.1 X.2} (β : ∀ i, A ⟶ pushforwardAlgebra B S hS (Q i))

/-- A family of morphisms $\beta_i$ from $\mathcal A$ to the direct images of $\mathcal O_{Q_i}$ is
compatible if $\beta_i$ and $\beta_j$ agree after pullback to every scheme over $Q_i \times_P Q_j$.
-/
def AlgebraMapsCompatible : Prop :=
  ∀ i j (W : BigFppfOver B S hS) (z : yonedaSpace B S hS W ⟶ X) (p : Over.mk z ⟶ Q i)
    (q : Over.mk z ⟶ Q j), p ≫ ι i = q ≫ ι j →
    β i ≫ pushforwardAlgebraMap B S hS p = β j ≫ pushforwardAlgebraMap B S hS q

variable {β}

omit hP hQ in
/-- The composite of two morphisms of algebras, on sections. -/
private theorem comp_right_app_apply {A C D : AlgebraSheaf.{u, u} B S hS X.1 X.2} (φ : A ⟶ C)
    (ψ : C ⟶ D) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : A.right.obj.obj U) :
    (φ ≫ ψ).right.hom.app U a = ψ.right.hom.app U (φ.right.hom.app U a) := by
  simp only [AlgebraSheaf.comp_right, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    CommRingCat.comp_apply]

omit hP hQ in
/-- The composite with a map of direct images, on sections. -/
theorem comp_pushforwardAlgebraMap_app {Q' Q'' : Over X}
    (φ : A ⟶ pushforwardAlgebra B S hS Q') (p : Q'' ⟶ Q')
    (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : A.right.obj.obj U) :
    (φ ≫ pushforwardAlgebraMap B S hS p).right.hom.app U a =
      (pushforwardRingMap B S hS p).hom.app U (φ.right.hom.app U a) :=
  comp_right_app_apply B S hS φ (pushforwardAlgebraMap B S hS p) U a

/-- Morphisms of algebras with equal composites with maps of direct images have equal composites on
sections. -/
private theorem pushforwardRingMap_app_eq_of_comp_eq {Q₁ Q₂ Q₃ : Over X}
    {φ : A ⟶ pushforwardAlgebra B S hS Q₁} {ψ : A ⟶ pushforwardAlgebra B S hS Q₂}
    {p : Q₃ ⟶ Q₁} {q : Q₃ ⟶ Q₂}
    (h : φ ≫ pushforwardAlgebraMap B S hS p = ψ ≫ pushforwardAlgebraMap B S hS q)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : A.right.obj.obj U)
    {b₁ : (pushforwardAlgebra B S hS Q₁).right.obj.obj U}
    {b₂ : (pushforwardAlgebra B S hS Q₂).right.obj.obj U}
    (h₁ : φ.right.hom.app U a = b₁) (h₂ : ψ.right.hom.app U a = b₂) :
    (pushforwardRingMap B S hS p).hom.app U b₁ = (pushforwardRingMap B S hS q).hom.app U b₂ := by
  subst h₁ h₂
  exact (comp_pushforwardAlgebraMap_app B S hS φ p U a).symm.trans
    ((congrArg (fun χ : A ⟶ pushforwardAlgebra B S hS Q₃ ↦ χ.right.hom.app U a) h).trans
      (comp_pushforwardAlgebraMap_app B S hS ψ q U a))

omit hP hQ in
/-- The condition of `AlgebraMapsCompatible` for an algebraic space over $X$ equal to a scheme over
$X$. -/
private theorem AlgebraMapsCompatible.comp_eq (hβ : AlgebraMapsCompatible B S hS ι β) {i j : I}
    {W : BigFppfOver B S hS} {z : yonedaSpace B S hS W ⟶ X} {Z : Over X} (e : Z = Over.mk z)
    (p : Z ⟶ Q i) (q : Z ⟶ Q j) (h : p ≫ ι i = q ≫ ι j) :
    β i ≫ pushforwardAlgebraMap B S hS p = β j ≫ pushforwardAlgebraMap B S hS q := by
  subst e
  exact hβ i j W z p q h

omit hP hQ in
/-- A family of sections is compatible if the condition holds for every algebraic space over $X$
equal to a scheme over $X$. -/
private theorem sectionsCompatible_of_forall {V : SmallEtale B S hS X.1}
    {b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V)}
    (hb : ∀ {i j : I} {W : BigFppfOver B S hS} {z : yonedaSpace B S hS W ⟶ X} {Z : Over X}
      (_ : Z = Over.mk z) (p : Z ⟶ Q i) (q : Z ⟶ Q j), p ≫ ι i = q ≫ ι j →
      (pushforwardRingMap B S hS p).hom.app (op V) (b i) =
        (pushforwardRingMap B S hS q).hom.app (op V) (b j)) : SectionsCompatible B S hS ι V b :=
  fun _ _ _ _ p q h ↦ hb rfl p q h

omit hP hQ in
/-- The images $b_i$ of a section of $\mathcal A$ under a compatible family of morphisms form a
compatible family of sections. -/
private theorem sectionsCompatible_of_forall_eq (hβ : AlgebraMapsCompatible B S hS ι β)
    {V : SmallEtale B S hS X.1} {a : A.right.obj.obj (op V)}
    {b : ∀ i, (pushforwardAlgebra B S hS (Q i)).right.obj.obj (op V)}
    (hb : ∀ i, (β i).right.hom.app (op V) a = b i) : SectionsCompatible B S hS ι V b :=
  sectionsCompatible_of_forall B S hS ι fun e p q h ↦
    pushforwardRingMap_app_eq_of_comp_eq B S hS (hβ.comp_eq B S hS ι e p q h) _ a (hb _) (hb _)

omit hP hQ in
/-- The images of a section of $\mathcal A$ under a compatible family of morphisms form a compatible
family of sections. -/
theorem sectionsCompatible_of_algebraMapsCompatible (hβ : AlgebraMapsCompatible B S hS ι β)
    (V : SmallEtale B S hS X.1) (a : A.right.obj.obj (op V)) :
    SectionsCompatible B S hS ι V (fun i ↦ (β i).right.hom.app (op V) a) :=
  sectionsCompatible_of_forall_eq B S hS ι hβ fun _ ↦ rfl

include hcov

/-- The section of the direct image of $\mathcal O_P$ defined by a section of $\mathcal A$ and a
compatible family of morphisms. -/
def descApp (hβ : AlgebraMapsCompatible B S hS ι β) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a : A.right.obj.obj U) : (pushforwardAlgebra B S hS P).right.obj.obj U :=
  (exists_pushforwardRingMap_app_of_covering B S hS hP hQ ι U.unop (hcov U.unop) _
    (sectionsCompatible_of_algebraMapsCompatible B S hS ι hβ U.unop a)).choose

/-- The image of this section in the direct image of $\mathcal O_{Q_i}$ is the image of the section
of $\mathcal A$ under $\beta_i$. -/
theorem pushforwardRingMap_app_descApp (hβ : AlgebraMapsCompatible B S hS ι β)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : A.right.obj.obj U) (i : I) :
    (pushforwardRingMap B S hS (ι i)).hom.app U (descApp B S hS hP hQ ι hcov hβ U a) =
      (β i).right.hom.app U a :=
  (exists_pushforwardRingMap_app_of_covering B S hS hP hQ ι U.unop (hcov U.unop) _
    (sectionsCompatible_of_algebraMapsCompatible B S hS ι hβ U.unop a)).choose_spec i

/-- Two sections of the direct image of $\mathcal O_P$ with equal images in the direct images of all
$\mathcal O_{Q_i}$ are equal. -/
theorem descApp_eq_of_forall (U : (SmallEtale B S hS X.1)ᵒᵖ)
    {c c' : (pushforwardAlgebra B S hS P).right.obj.obj U}
    (h : ∀ i, (pushforwardRingMap B S hS (ι i)).hom.app U c =
      (pushforwardRingMap B S hS (ι i)).hom.app U c') : c = c' :=
  pushforwardRingMap_app_injective_of_covering B S hS hP hQ ι U.unop (hcov U.unop) h

/-- The ring map on sections defined by a compatible family of morphisms. -/
def descRingHom (hβ : AlgebraMapsCompatible B S hS ι β) (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    A.right.obj.obj U ⟶ (pushforwardAlgebra B S hS P).right.obj.obj U :=
  CommRingCat.ofHom (R := A.right.obj.obj U) (S := (pushforwardAlgebra B S hS P).right.obj.obj U)
  { toFun := descApp B S hS hP hQ ι hcov hβ U
    map_one' := descApp_eq_of_forall B S hS hP hQ ι hcov U
      fun i ↦ by rw [pushforwardRingMap_app_descApp, map_one, map_one]
    map_mul' a a' := descApp_eq_of_forall B S hS hP hQ ι hcov U
      fun i ↦ by rw [pushforwardRingMap_app_descApp, map_mul, map_mul,
        pushforwardRingMap_app_descApp, pushforwardRingMap_app_descApp]
    map_zero' := descApp_eq_of_forall B S hS hP hQ ι hcov U
      fun i ↦ by rw [pushforwardRingMap_app_descApp, map_zero, map_zero]
    map_add' a a' := descApp_eq_of_forall B S hS hP hQ ι hcov U
      fun i ↦ by rw [pushforwardRingMap_app_descApp, map_add, map_add,
        pushforwardRingMap_app_descApp, pushforwardRingMap_app_descApp] }

/-- The value of this ring map. -/
theorem descRingHom_apply (hβ : AlgebraMapsCompatible B S hS ι β)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : A.right.obj.obj U) :
    descRingHom B S hS hP hQ ι hcov hβ U a = descApp B S hS hP hQ ι hcov hβ U a :=
  rfl

/-- The morphism from $\mathcal A$ to the direct image of $\mathcal O_P$ defined by a compatible
family of morphisms. -/
def descPushforwardAlgebra (hβ : AlgebraMapsCompatible B S hS ι β) :
    A ⟶ pushforwardAlgebra B S hS P where
  right :=
    { hom :=
      { app := descRingHom B S hS hP hQ ι hcov hβ
        naturality := fun U U' f ↦ by
          ext a
          refine descApp_eq_of_forall B S hS hP hQ ι hcov U' fun i ↦ ?_
          have h₁ := ConcreteCategory.congr_hom ((β i).right.hom.naturality f) a
          have h₂ := ConcreteCategory.congr_hom
            ((pushforwardRingMap B S hS (ι i)).hom.naturality f)
            (descApp B S hS hP hQ ι hcov hβ U a)
          simp only [CommRingCat.comp_apply] at h₁ h₂
          simp only [CommRingCat.comp_apply, descRingHom_apply]
          rw [h₂, pushforwardRingMap_app_descApp, pushforwardRingMap_app_descApp]
          exact h₁ } }
  comm U r := descApp_eq_of_forall B S hS hP hQ ι hcov U fun i ↦ by
    change (pushforwardRingMap B S hS (ι i)).hom.app U
        (descApp B S hS hP hQ ι hcov hβ U (A.algebraMap U r)) = _
    rw [pushforwardRingMap_app_descApp, (β i).comm]
    exact ((pushforwardAlgebraMap B S hS (ι i)).comm U r).symm

/-- The composite of this morphism with the map to the direct image of $\mathcal O_{Q_i}$ is
$\beta_i$. -/
theorem descPushforwardAlgebra_comp (hβ : AlgebraMapsCompatible B S hS ι β) (i : I) :
    descPushforwardAlgebra B S hS hP hQ ι hcov hβ ≫ pushforwardAlgebraMap B S hS (ι i) =
      β i := by
  refine AlgebraSheaf.Hom.ext (Sheaf.hom_ext ?_)
  refine NatTrans.ext (funext fun U ↦ ?_)
  ext a
  rw [comp_pushforwardAlgebraMap_app]
  exact pushforwardRingMap_app_descApp B S hS hP hQ ι hcov hβ U a i

/-- Two morphisms from $\mathcal A$ to the direct image of $\mathcal O_P$ with equal composites with
the maps to the direct images of all $\mathcal O_{Q_i}$ are equal. -/
theorem hom_ext_of_covering {α α' : A ⟶ pushforwardAlgebra B S hS P}
    (h : ∀ i, α ≫ pushforwardAlgebraMap B S hS (ι i) = α' ≫ pushforwardAlgebraMap B S hS (ι i)) :
    α = α' := by
  refine AlgebraSheaf.Hom.ext (Sheaf.hom_ext ?_)
  refine NatTrans.ext (funext fun U ↦ ?_)
  ext a
  refine descApp_eq_of_forall B S hS hP hQ ι hcov U fun i ↦ ?_
  exact pushforwardRingMap_app_eq_of_comp_eq B S hS (h i) U a rfl rfl

/-- A compatible family of morphisms from $\mathcal A$ to the direct images of $\mathcal O_{Q_i}$
comes from a unique morphism to the direct image of $\mathcal O_P$. -/
theorem existsUnique_pushforwardAlgebra_lift_of_covering
    (hβ : AlgebraMapsCompatible B S hS ι β) :
    ∃! α : A ⟶ pushforwardAlgebra B S hS P,
      ∀ i, α ≫ pushforwardAlgebraMap B S hS (ι i) = β i :=
  ⟨descPushforwardAlgebra B S hS hP hQ ι hcov hβ,
    descPushforwardAlgebra_comp B S hS hP hQ ι hcov hβ,
    fun _α hα ↦ hom_ext_of_covering B S hS hP hQ ι hcov fun i ↦
      (hα i).trans (descPushforwardAlgebra_comp B S hS hP hQ ι hcov hβ i).symm⟩

end Algebra

end AlgebraicGeometry.Space
