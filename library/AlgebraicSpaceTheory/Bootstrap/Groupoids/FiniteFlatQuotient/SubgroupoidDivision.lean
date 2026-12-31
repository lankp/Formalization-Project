/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/SubgroupoidDivision.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FiniteFreeResidueExtension
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Scheme.DescentTransport
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IdempotentRank
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.TensorPushout
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.ArrowDescentEffective
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.DescendedOperations
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.QuotientArrows
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.Representability
public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpenRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange

/-!
# Quotient of a groupoid scheme by a finite locally free subgroupoid

Let `R` be a groupoid scheme over `S` on an affine scheme `U` whose map `(t, s) : R ⟶ U ×_S U` is
separated, locally quasi-finite and locally of finite type, and let `P` be a subgroupoid that is an
equivalence relation with finite locally free source and target.  Then `U/P` is an affine scheme
`Ū`, the map `U ⟶ Ū` is finite locally free, and `R` is the restriction of a groupoid scheme on `Ū`.

## Main definitions

* `AlgebraicGeometry.GroupoidQuotientArrows.ofSubgroupoid`: the quotient arrows for `U ⟶ Ū` given by
  a subgroupoid whose arrows are the kernel pair of `U ⟶ Ū`.
* `AlgebraicGeometry.GroupoidQuotientArrows.arrowTransport`: the descent datum on `R` along
  `U ×_S U ⟶ Ū ×_S Ū` given by quotient arrows.

## Main results

* `AlgebraicGeometry.GroupoidQuotientArrows.exists_groupoid_division`: a groupoid scheme with
  quotient arrows for a finite locally free surjection `U ⟶ Ū`, whose map `(t, s)` is separated,
  locally quasi-finite and locally of finite type, is the restriction of a groupoid scheme on `Ū`.
* `AlgebraicGeometry.exists_finiteFlatQuotient_isAffine_of_mono_groupoidPreRelation`: the statement
  above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04S4
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- A groupoid scheme whose target and source are jointly monomorphic is an equivalence relation. -/
theorem isEquivalenceRelation_of_mono_groupoidPreRelation (G : GroupoidScheme S)
    [Mono (groupoidPreRelation G)] : IsEquivalenceRelation G.target G.source :=
  (isEquivalenceRelation_iff_mono_prodLift G.target G.source).2
    ⟨inferInstance, groupoidPreRelation_isPreEquivalenceRelation G⟩

namespace GroupoidQuotientArrows

/-! ### The quotient arrows of a subgroupoid whose arrows are a kernel pair -/

section Subgroupoid

variable {G H : GroupoidScheme S} (i : GroupoidScheme.Hom H G) [IsIso i.mapObjects]
  {Ub : Over S} {q : H.objects ⟶ Ub} (hq : IsPullback H.target H.source q q)

/-- The arrow of the subgroupoid from `y` to `x`, for two points of the objects with the same image
in the quotient. -/
def subgroupoidArrow {T : Over S} (x y : T ⟶ G.objects)
    (h : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q) : T ⟶ H.arrows :=
  hq.lift (x ≫ inv i.mapObjects) (y ≫ inv i.mapObjects) (by simpa only [Category.assoc] using h)

/-- The target of the subgroupoid arrow from `y` to `x` is `x`. -/
@[simp]
lemma subgroupoidArrow_target {T : Over S} (x y : T ⟶ G.objects)
    (h : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q) :
    subgroupoidArrow i hq x y h ≫ H.target = x ≫ inv i.mapObjects :=
  hq.lift_fst _ _ _

/-- The source of the subgroupoid arrow from `y` to `x` is `y`. -/
@[simp]
lemma subgroupoidArrow_source {T : Over S} (x y : T ⟶ G.objects)
    (h : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q) :
    subgroupoidArrow i hq x y h ≫ H.source = y ≫ inv i.mapObjects :=
  hq.lift_snd _ _ _

/-- The arrow of the subgroupoid from `y` to `x` is the pullback of the universal one along
`(x, y)`. -/
lemma lift_subgroupoidArrow {T : Over S} (x y : T ⟶ G.objects)
    (h : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q) :
    pullback.lift x y h ≫ subgroupoidArrow i hq (pullback.fst _ _) (pullback.snd _ _)
        pullback.condition = subgroupoidArrow i hq x y h :=
  hq.hom_ext (by simp only [Category.assoc, subgroupoidArrow_target, pullback.lift_fst_assoc])
    (by simp only [Category.assoc, subgroupoidArrow_source, pullback.lift_snd_assoc])

/-- The composite of the subgroupoid arrows from `z` to `y` and from `y` to `x` is the one from `z`
to `x`. -/
lemma compose_subgroupoidArrow {T : Over S} (x y z : T ⟶ G.objects)
    (hxy : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q)
    (hyz : y ≫ inv i.mapObjects ≫ q = z ≫ inv i.mapObjects ≫ q)
    (w : subgroupoidArrow i hq x y hxy ≫ H.source = subgroupoidArrow i hq y z hyz ≫ H.target) :
    H.compose (subgroupoidArrow i hq x y hxy) (subgroupoidArrow i hq y z hyz) w =
      subgroupoidArrow i hq x z (hxy.trans hyz) :=
  hq.hom_ext (by simp [groupoidCompose_target]) (by simp [groupoidCompose_source])

/-- The quotient arrows of a subgroupoid.  Let `H ⟶ G` be a morphism of groupoid schemes that is an
isomorphism on objects, and let the arrows of `H` be the kernel pair of `q : U ⟶ Ū`.  The arrow of
`H` between two points of `U` with the same image in `Ū` gives a system of quotient arrows of `G`
for `q`. -/
def ofSubgroupoid : GroupoidQuotientArrows G (inv i.mapObjects ≫ q) where
  hom := subgroupoidArrow i hq (pullback.fst _ _) (pullback.snd _ _) pullback.condition ≫
    i.mapArrows
  hom_target := by
    rw [Category.assoc, i.map_target, ← Category.assoc, subgroupoidArrow_target,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  hom_source := by
    rw [Category.assoc, i.map_source, ← Category.assoc, subgroupoidArrow_source,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  hom_comp := by
    intro T a b c hab hbc
    have e : ∀ (x y : T ⟶ G.objects)
        (h : x ≫ inv i.mapObjects ≫ q = y ≫ inv i.mapObjects ≫ q),
        pullback.lift x y h ≫ subgroupoidArrow i hq (pullback.fst _ _) (pullback.snd _ _)
            pullback.condition ≫ i.mapArrows = subgroupoidArrow i hq x y h ≫ i.mapArrows :=
      fun x y h ↦ by rw [← Category.assoc, lift_subgroupoidArrow]
    have w : subgroupoidArrow i hq a b hab ≫ H.source =
        subgroupoidArrow i hq b c hbc ≫ H.target := by simp
    have w' : (subgroupoidArrow i hq a b hab ≫ i.mapArrows) ≫ G.source =
        (subgroupoidArrow i hq b c hbc ≫ i.mapArrows) ≫ G.target := by
      rw [Category.assoc, Category.assoc, i.map_source, i.map_target, ← Category.assoc,
        ← Category.assoc, w]
    calc _ = G.compose (subgroupoidArrow i hq a b hab ≫ i.mapArrows)
          (subgroupoidArrow i hq b c hbc ≫ i.mapArrows) w' :=
          groupoidCompose_arrow_eq _ _ _ _ _ _ (e a b hab) (e b c hbc)
      _ = H.compose (subgroupoidArrow i hq a b hab) (subgroupoidArrow i hq b c hbc) w ≫
          i.mapArrows := (i.map_comp T _ _ w w').symm
      _ = subgroupoidArrow i hq a c (hab.trans hbc) ≫ i.mapArrows := by
          rw [compose_subgroupoidArrow]
      _ = _ := (e a c (hab.trans hbc)).symm

end Subgroupoid

/-! ### The twist as a descent transport along `U ×_S U ⟶ Ū ×_S Ū` -/

section Transport

variable {G : GroupoidScheme S} {Ub : Over S} {q : G.objects ⟶ Ub}
  (K : GroupoidQuotientArrows G q)

section Points

variable {T : Over (Ub ⨯ Ub)} (a : T ⟶ Over.mk (groupoidPreRelation G ≫ prod.map q q))
  (b : T ⟶ Over.mk (prod.map q q))

/-- If an arrow `a` and a pair of points `b` lie over the same point of `Ū ×_S Ū`, the first point
of `b` and the target of `a` have the same image in `Ū`. -/
lemma transport_target : (b.left ≫ prod.fst) ≫ q = (a.left ≫ G.target) ≫ q := by
  simpa only [Over.mk_hom, Category.assoc, prod.map_fst, groupoidPreRelation,
    prod.lift_fst_assoc] using (congrArg (· ≫ (prod.fst : (Ub ⨯ Ub : Over S) ⟶ Ub))
      ((Over.w a).trans (Over.w b).symm)).symm

/-- If an arrow `a` and a pair of points `b` lie over the same point of `Ū ×_S Ū`, the source of `a`
and the second point of `b` have the same image in `Ū`. -/
lemma transport_source : (a.left ≫ G.source) ≫ q = (b.left ≫ prod.snd) ≫ q := by
  simpa only [Over.mk_hom, Category.assoc, prod.map_snd, groupoidPreRelation,
    prod.lift_snd_assoc] using congrArg (· ≫ (prod.snd : (Ub ⨯ Ub : Over S) ⟶ Ub))
      ((Over.w a).trans (Over.w b).symm)

/-- The arrow `a`, composed with quotient arrows to an arrow between the points of the pair `b`. -/
def transportHom : T.left ⟶ G.arrows :=
  K.twistHom a.left rfl rfl (transport_target a b) (transport_source a b)

/-- The target and the source of the twisted arrow form the pair `b`. -/
lemma transportHom_preRelation : K.transportHom a b ≫ groupoidPreRelation G = b.left := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.lift_fst, transportHom, twistHom_target]
  · rw [Category.assoc, prod.lift_snd, transportHom, twistHom_source]

end Points

/-- The descent datum on the arrows over `U ×_S U` along `U ×_S U ⟶ Ū ×_S Ū`: it sends an arrow `r`
and a pair `(a, b)` over the same point of `Ū ×_S Ū` to `[a, t r] ∘ r ∘ [s r, b]`. -/
def arrowTransport : DescentTransport (Over.homMk (groupoidPreRelation G) :
    Over.mk (groupoidPreRelation G ≫ prod.map q q) ⟶ Over.mk (prod.map q q)) where
  move a b := Over.homMk (K.transportHom a b) (by
    simp only [Over.mk_hom]
    rw [← Category.assoc, K.transportHom_preRelation]
    exact Over.w b)
  base a b := Over.OverMorphism.ext (K.transportHom_preRelation a b)
  refl a := Over.OverMorphism.ext (by
    simp only [Over.homMk_left, transportHom]
    apply K.twistHom_self <;> simp [groupoidPreRelation])
  trans a b c := Over.OverMorphism.ext
    (K.twistHom_twistHom a.left rfl rfl _ _ rfl rfl _ _ _ _)
  naturality f a b := Over.OverMorphism.ext
    (K.twistHom_pre a.left rfl rfl _ _ f.left rfl rfl _ _ (Category.assoc _ _ _)
      (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _))

/-- A morphism on the arrows that is invariant for the descent datum is invariant under composition
with quotient arrows. -/
lemma twistHom_comp_of_transport {A : Over S} {r : G.arrows ⟶ A}
    (hr : ∀ {T : Over (Ub ⨯ Ub)} (a : T ⟶ Over.mk (groupoidPreRelation G ≫ prod.map q q))
      (b : T ⟶ Over.mk (prod.map q q)), (K.arrowTransport.move a b).left ≫ r = a.left ≫ r)
    {T : Over S} (f : T ⟶ G.arrows) {x y a b : T ⟶ G.objects} (hx : f ≫ G.source = x)
    (hy : f ≫ G.target = y) (ha : a ≫ q = y ≫ q) (hb : x ≫ q = b ≫ q) :
    K.twistHom f hx hy ha hb ≫ r = f ≫ r := by
  subst hx hy
  let T' : Over (Ub ⨯ Ub) := Over.mk (f ≫ groupoidPreRelation G ≫ prod.map q q)
  let aa : T' ⟶ Over.mk (groupoidPreRelation G ≫ prod.map q q) := Over.homMk f
  let bb : T' ⟶ Over.mk (prod.map q q) := Over.homMk (prod.lift a b) (by
    refine prod.hom_ext ?_ ?_
    · simpa only [T', Over.mk_hom, Category.assoc, prod.map_fst, prod.lift_fst_assoc,
        groupoidPreRelation] using ha
    · simpa only [T', Over.mk_hom, Category.assoc, prod.map_snd, prod.lift_snd_assoc,
        groupoidPreRelation] using hb.symm)
  have e : K.twistHom f rfl rfl ha hb =
      K.twistHom aa.left rfl rfl (transport_target aa bb) (transport_source aa bb) :=
    K.twistHom_congr _ _ _ _ _ _ _ _ rfl (by simp [bb]) (by simp [bb])
  rw [e]
  exact hr aa bb

end Transport

/-! ### Invariance of the descended arrow scheme under the groupoid operations -/

section Invariance

variable {G : GroupoidScheme S} {Ub : Over S} {q : G.objects ⟶ Ub}
  (K : GroupoidQuotientArrows G q) {A : Over S} {r : G.arrows ⟶ A} {j : A ⟶ Ub ⨯ Ub}
  (hp : IsPullback r (groupoidPreRelation G) j (prod.map q q))
  (hr : ∀ {T : Over S} (f : T ⟶ G.arrows) {x y a b : T ⟶ G.objects}
    (hx : f ≫ G.source = x) (hy : f ≫ G.target = y) (ha : a ≫ q = y ≫ q)
    (hb : x ≫ q = b ≫ q), K.twistHom f hx hy ha hb ≫ r = f ≫ r)
include hp

omit hp in
/-- The identity arrow at a point `x` is the identity of `x` in the groupoid of points. -/
lemma evaluationMk_identity {T : Over S} (x : T ⟶ G.objects)
    (h₁ : (x ≫ G.identity) ≫ G.source = x) (h₂ : (x ≫ G.identity) ≫ G.target = x) :
    evaluationMk (x ≫ G.identity) h₁ h₂ = 𝟙 (evalObj x) :=
  GroupoidScheme.EvaluationHom.ext rfl

omit hp in
/-- The inverse of an arrow is its inverse in the groupoid of points. -/
lemma evaluationMk_inverse {T : Over S} (f : T ⟶ G.arrows) {x y : T ⟶ G.objects}
    (hx : f ≫ G.source = x) (hy : f ≫ G.target = y)
    (hx' : (f ≫ G.inverse) ≫ G.source = y) (hy' : (f ≫ G.inverse) ≫ G.target = x) :
    evaluationMk (f ≫ G.inverse) hx' hy' = inv (evaluationMk f hx hy) :=
  Groupoid.inv_eq_inv (evaluationMk f hx hy)

omit hp in
/-- The composite of two arrows is their composite in the groupoid of points. -/
lemma evaluationMk_compose {T : Over S} (f g : T ⟶ G.arrows) (w : f ≫ G.source = g ≫ G.target)
    {x m y : T ⟶ G.objects} (hgx : g ≫ G.source = x) (hgm : g ≫ G.target = m)
    (hfm : f ≫ G.source = m) (hfy : f ≫ G.target = y)
    (hx : G.compose f g w ≫ G.source = x) (hy : G.compose f g w ≫ G.target = y) :
    evaluationMk (G.compose f g w) hx hy = evaluationMk g hgx hgm ≫ evaluationMk f hfm hfy :=
  GroupoidScheme.EvaluationHom.ext rfl

omit hp in
/-- The inverse of the quotient arrow from `b` to `a` is the quotient arrow from `a` to `b`. -/
lemma inv_rel {T : Over S} {a b : T ⟶ G.objects} (h : a ≫ q = b ≫ q) :
    inv (K.rel h) = K.rel h.symm := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [K.rel_comp, K.rel_refl]

/-- The second projection of the descended arrows is compatible with the source. -/
lemma source_comp_eq : r ≫ j ≫ prod.snd = G.source ≫ q := by
  simpa [groupoidPreRelation] using congrArg (· ≫ prod.snd) hp.w

/-- The first projection of the descended arrows is compatible with the target. -/
lemma target_comp_eq : r ≫ j ≫ prod.fst = G.target ≫ q := by
  simpa [groupoidPreRelation] using congrArg (· ≫ prod.fst) hp.w

include hr in
/-- Two arrows with the same image in the descended arrows differ by quotient arrows. -/
lemma exists_evaluationMk_eq {T : Over S} {f g : T ⟶ G.arrows} (h : f ≫ r = g ≫ r)
    {x y x' y' : T ⟶ G.objects} (hx : f ≫ G.source = x) (hy : f ≫ G.target = y)
    (hx' : g ≫ G.source = x') (hy' : g ≫ G.target = y') :
    ∃ (h₁ : x ≫ q = x' ≫ q) (h₂ : y' ≫ q = y ≫ q),
      evaluationMk g hx' hy' = K.rel h₁ ≫ evaluationMk f hx hy ≫ K.rel h₂ := by
  have key : ∀ (p : Ub ⨯ Ub ⟶ Ub) (c : G.arrows ⟶ G.objects) {u v : T ⟶ G.objects},
      r ≫ j ≫ p = c ≫ q → f ≫ c = u → g ≫ c = v → u ≫ q = v ≫ q := by
    rintro p c u v hc rfl rfl
    rw [Category.assoc, Category.assoc, ← hc, reassoc_of% h]
  have h₁ := key _ _ (source_comp_eq hp) hx hx'
  have h₂ := (key _ _ (target_comp_eq hp) hy hy').symm
  refine ⟨h₁, h₂, ?_⟩
  apply GroupoidScheme.EvaluationHom.ext
  change g = K.twistHom f hx hy h₂ h₁
  apply hp.hom_ext
  · rw [hr, h]
  · refine prod.hom_ext ?_ ?_
    · simp only [groupoidPreRelation, Category.assoc, prod.lift_fst, hy', twistHom_target]
    · simp only [groupoidPreRelation, Category.assoc, prod.lift_snd, hx', twistHom_source]

omit hp in
include hr in
/-- Two arrows that differ by quotient arrows have the same image in the descended arrows. -/
lemma comp_eq_of_evaluationMk_eq {T : Over S} {f g : T ⟶ G.arrows}
    {x y x' y' : T ⟶ G.objects} (hx : f ≫ G.source = x) (hy : f ≫ G.target = y)
    (hx' : g ≫ G.source = x') (hy' : g ≫ G.target = y') (h₁ : x ≫ q = x' ≫ q)
    (h₂ : y' ≫ q = y ≫ q)
    (h : evaluationMk g hx' hy' = K.rel h₁ ≫ evaluationMk f hx hy ≫ K.rel h₂) :
    g ≫ r = f ≫ r := by
  rw [show g = K.twistHom f hx hy h₂ h₁ from congrArg GroupoidScheme.EvaluationHom.arrow h, hr]

omit hp in
include hr in
/-- The identity arrows at two points with the same image in `Ū` have the same image in the
descended arrows. -/
lemma identity_comp_eq {T : Over S} (x y : T ⟶ G.objects) (hxy : x ≫ q = y ≫ q) :
    x ≫ G.identity ≫ r = y ≫ G.identity ≫ r := by
  have hs : ∀ z : T ⟶ G.objects, (z ≫ G.identity) ≫ G.source = z := fun z ↦ by
    rw [Category.assoc, G.source_identity, Category.comp_id]
  have ht : ∀ z : T ⟶ G.objects, (z ≫ G.identity) ≫ G.target = z := fun z ↦ by
    rw [Category.assoc, G.target_identity, Category.comp_id]
  have h := K.comp_eq_of_evaluationMk_eq hr (hs x) (ht x) (hs y) (ht y) hxy hxy.symm (by
    rw [evaluationMk_identity, evaluationMk_identity, Category.id_comp, K.rel_comp, K.rel_refl])
  simpa only [Category.assoc] using h.symm

include hr in
/-- The inverses of two arrows with the same image in the descended arrows have the same image. -/
lemma inverse_comp_eq {T : Over S} (a b : T ⟶ G.arrows) (h : a ≫ r = b ≫ r) :
    a ≫ G.inverse ≫ r = b ≫ G.inverse ≫ r := by
  obtain ⟨h₁, h₂, he⟩ := K.exists_evaluationMk_eq hp hr h rfl rfl rfl rfl
  have hs : ∀ c : T ⟶ G.arrows, (c ≫ G.inverse) ≫ G.source = c ≫ G.target := fun c ↦ by
    rw [Category.assoc, G.source_inverse]
  have ht : ∀ c : T ⟶ G.arrows, (c ≫ G.inverse) ≫ G.target = c ≫ G.source := fun c ↦ by
    rw [Category.assoc, G.target_inverse]
  have h' := K.comp_eq_of_evaluationMk_eq hr (hs a) (ht a) (hs b) (ht b) h₂.symm h₁.symm (by
    rw [evaluationMk_inverse b rfl rfl, evaluationMk_inverse a rfl rfl, he, IsIso.inv_comp,
      IsIso.inv_comp, K.inv_rel, K.inv_rel, Category.assoc])
  simpa only [Category.assoc] using h'.symm

include hr in
/-- The composites of arrows with the same images in the descended arrows have the same image. -/
lemma compose_comp_eq {T : Over S} (a b c d : T ⟶ G.arrows) (w : a ≫ G.source = b ≫ G.target)
    (w' : c ≫ G.source = d ≫ G.target) (hac : a ≫ r = c ≫ r) (hbd : b ≫ r = d ≫ r) :
    G.compose a b w ≫ r = G.compose c d w' ≫ r := by
  obtain ⟨h₁, h₂, hca⟩ := K.exists_evaluationMk_eq hp hr hac rfl rfl rfl rfl
  obtain ⟨h₃, h₄, hdb⟩ := K.exists_evaluationMk_eq hp hr hbd rfl w.symm rfl w'.symm
  exact (K.comp_eq_of_evaluationMk_eq hr (groupoidCompose_source G a b w)
    (groupoidCompose_target G a b w) (groupoidCompose_source G c d w')
    (groupoidCompose_target G c d w') h₃ h₂ (by
      rw [evaluationMk_compose c d w' rfl w'.symm rfl rfl, hca, hdb,
        evaluationMk_compose a b w rfl w.symm rfl rfl]
      simp only [Category.assoc]
      rw [← Category.assoc (K.rel h₄), K.rel_comp, K.rel_refl, Category.id_comp])).symm

end Invariance

/-! ### The groupoid on the quotient -/

/-- A finite locally free surjection generates a covering sieve of the fppf topology on schemes over
`S`. -/
lemma singletonCover_fppf {X Y : Over S} (f : X ⟶ Y) [IsFiniteLocallyFree f.left]
    [Surjective f.left] : SingletonCover (Scheme.fppfTopology.over S) f := by
  have := IsFiniteLocallyFree.flat f.left
  have := IsFiniteLocallyFree.locallyOfFinitePresentation f.left
  rw [SingletonCover, ← Sieve.generateSingleton_eq, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_generate, ← Sieve.arrows_generate_map_eq_functorPushforward,
    Sieve.generate_sieve, Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck f.left.singleton_mem_fppfPrecoverage

/-- Let `q : U ⟶ Ū` be a finite locally free surjection with a system of quotient arrows of the
groupoid scheme `G` on `U`, and let `(t, s) : R ⟶ U ×_S U` be separated, locally quasi-finite and
locally of finite type.  Then `G` is the restriction along `q` of a groupoid scheme on `Ū`. -/
theorem exists_groupoid_division {G : GroupoidScheme S} {Ub : Over S} {q : G.objects ⟶ Ub}
    (K : GroupoidQuotientArrows G q) [Surjective q.left] [IsFiniteLocallyFree q.left]
    [IsSeparated (groupoidPreRelation G).left] [LocallyQuasiFinite (groupoidPreRelation G).left]
    [LocallyOfFiniteType (groupoidPreRelation G).left] :
    ∃ (K' : GroupoidScheme S) (he : K'.objects = Ub) (F : GroupoidScheme.Hom G K'),
      F.mapObjects = q ≫ eqToHom he.symm ∧
        IsPullback F.mapArrows (groupoidPreRelation G) (groupoidPreRelation K')
          (prod.map F.mapObjects F.mapObjects) ∧
        ∀ T : Over S, Nonempty (F.evaluation T).FullyFaithful := by
  obtain ⟨A, j, r, hp, hr⟩ :=
    exists_effectiveTransport (groupoidPreRelation G) (prod.map q q) K.arrowTransport
  have hj : prod.lift (j ≫ prod.fst) (j ≫ prod.snd) = j := by
    refine prod.hom_ext ?_ ?_ <;> simp
  have hp' : IsPullback r (prod.lift G.target G.source)
      (prod.lift (j ≫ prod.fst) (j ≫ prod.snd)) (prod.map q q) := by
    rwa [hj]
  have hq := singletonCover_fppf q
  obtain ⟨D⟩ := exists_descendedOperations q r (j ≫ prod.snd) (j ≫ prod.fst) hp' hq
    (K.identity_comp_eq (K.twistHom_comp_of_transport hr))
    (K.inverse_comp_eq hp (K.twistHom_comp_of_transport hr))
    (K.compose_comp_eq hp (K.twistHom_comp_of_transport hr))
  exact D.exists_groupoid hp' hq

end GroupoidQuotientArrows

/-- **Stacks 04S4.** Let `G = (U, R, s, t, c)` be a groupoid scheme over `S` on an affine scheme `U`
whose map `(t, s) : R ⟶ U ×_S U` is separated, locally quasi-finite and locally of finite type.  Let
`i : H ⟶ G` be a morphism of groupoid schemes that is an isomorphism on objects, where `H` is an
equivalence relation with finite locally free source and target.  Then `H` has an affine quotient
`Ū`, for which `U ⟶ Ū` is finite locally free, surjective and has the arrows of `H` as kernel pair,
and `G` is the restriction along `U ⟶ Ū` of a groupoid scheme on `Ū`.
See also [SGA 3, V 4.1]. -/
@[stacks 04S4]
theorem exists_finiteFlatQuotient_isAffine_of_mono_groupoidPreRelation (G H : GroupoidScheme S)
    (i : GroupoidScheme.Hom H G) [IsIso i.mapObjects]
    [IsFiniteLocallyFree H.source.left] [IsFiniteLocallyFree H.target.left]
    [Mono (groupoidPreRelation H)] [IsAffine G.objects.left]
    [IsSeparated (groupoidPreRelation G).left] [LocallyQuasiFinite (groupoidPreRelation G).left]
    [LocallyOfFiniteType (groupoidPreRelation G).left] :
    ∃ Q : FiniteFlatQuotient H, IsAffine Q.space.left ∧
      ∃ (K : GroupoidScheme S) (he : K.objects = Q.space) (F : GroupoidScheme.Hom G K),
        F.mapObjects = (inv i.mapObjects ≫ Q.quotientMap) ≫ eqToHom he.symm ∧
          IsPullback F.mapArrows (groupoidPreRelation G) (groupoidPreRelation K)
            (prod.map F.mapObjects F.mapObjects) ∧
          ∀ T : Over S, Nonempty (F.evaluation T).FullyFaithful := by
  have : IsAffine H.objects.left := IsAffine.of_isIso i.mapObjects.left
  have _ : IsAffine H.arrows.left := arrows_isAffine H
  have _ : IsEquivalenceRelation H.target H.source :=
    isEquivalenceRelation_of_mono_groupoidPreRelation H
  have hQ : IsAffine (quotientOver H).left := by
    rw [quotientOver_left]
    infer_instance
  let Q : FiniteFlatQuotient H := affineFiniteFlatQuotient H
  refine ⟨Q, hQ, ?_⟩
  have := Q.finiteLocallyFree
  have := Q.surjective
  have : IsFiniteLocallyFree (inv i.mapObjects).left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFiniteLocallyFree (inv i.mapObjects ≫ Q.quotientMap).left :=
    isFiniteLocallyFree_comp (inv i.mapObjects).left Q.quotientMap.left
  have : Surjective (inv i.mapObjects ≫ Q.quotientMap).left := by
    rw [Over.comp_left]
    infer_instance
  exact (GroupoidQuotientArrows.ofSubgroupoid i Q.kernelPair).exists_groupoid_division

end AlgebraicGeometry

end

end
