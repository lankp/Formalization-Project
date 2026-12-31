/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesSheafLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesFibreProduct

/-!
# The functor of quadruples as a limit over quasi-compact schemes

For a presheaf `Φ` on the site, `T ↦ lim Φ(W)` over the quasi-compact `W ⟶ T` is a presheaf.  If `X`
is a sheaf, then a compatible family of points `W ⟶ X` comes from a unique point `T ⟶ X`.  So an
element of the limit of the functor of quadruples is a point `T ⟶ X` with a compatible family of
quadruples over the restrictions of this point (Stacks 084A).

## Main definitions

* `AlgebraicGeometry.Space.SiteQcExtension`: the elements of the limit.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.quadrupleFunctor`: the limit of the functor of
  quadruples.

## Main results

* `AlgebraicGeometry.Space.existsUnique_glue_compactSpace`: compatible points of a sheaf on the
  quasi-compact schemes over `T` glue.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.limPointEquiv`: the two descriptions of the
  functor of quadruples agree.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe v u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The limit over the quasi-compact schemes -/

/-- The compatible families of elements of `Φ(W)` for the morphisms `w : W ⟶ T` with `W`
quasi-compact. -/
structure SiteQcExtension (Φ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v) (T : BigFppfOver B S hS) where
  /-- The value at `w : W ⟶ T`. -/
  val (W : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (w : W ⟶ T) : Φ.obj (op W)
  /-- The values are compatible with restriction. -/
  compat (W W' : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) (h : W' ⟶ W) (w : W ⟶ T) :
    Φ.map h.op (val W hW w) = val W' hW' (h ≫ w)

namespace SiteQcExtension

variable {Φ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}

/-- Two families are equal if they have the same values. -/
@[ext] theorem ext {T : BigFppfOver B S hS} {s s' : SiteQcExtension Φ T}
    (h : ∀ W hW w, s.val W hW w = s'.val W hW w) : s = s' := by
  obtain ⟨v, c⟩ := s
  obtain ⟨v', c'⟩ := s'
  obtain rfl : v = v' := funext fun W ↦ funext fun hW ↦ funext fun w ↦ h W hW w
  rfl

/-- The restriction of a family along `τ : T' ⟶ T`. -/
def pullback {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (s : SiteQcExtension Φ T) :
    SiteQcExtension Φ T' where
  val W hW w := s.val W hW (w ≫ τ)
  compat W W' hW hW' h w := s.compat W W' hW hW' h (w ≫ τ)

/-- The presheaf of the families. -/
def functor (Φ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (max (u + 1) v)
    where
  obj T := SiteQcExtension Φ T.unop
  map τ := TypeCat.ofHom (pullback τ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value at `w` of the restriction of `s` along `τ` is the value of `s` at the composite. -/
@[simp] theorem functor_map_val {T T' : (BigFppfOver B S hS)ᵒᵖ} (τ : T ⟶ T')
    (s : SiteQcExtension Φ T.unop) (W : BigFppfOver B S hS)
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T'.unop) :
    ((functor Φ).map τ s).val W hW w = s.val W hW (w ≫ τ.unop) := rfl

end SiteQcExtension

/-! ### Points of a sheaf on quasi-compact opens -/

/-- A quasi-compact open of a scheme is a quasi-compact scheme. -/
theorem compactSpace_opensObject (Y : BigFppfOver B S hS)
    (V : ((BigFppfOver.toScheme B S hS).obj Y).CompactOpens) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS Y V.1)) :=
  isCompact_iff_compactSpace.mp V.2

/-- The quasi-compact opens of `Y` generate a covering sieve. -/
theorem sieve_compactOpens_mem (Y : BigFppfOver B S hS) :
    Sieve.ofArrows (fun V : ((BigFppfOver.toScheme B S hS).obj Y).CompactOpens ↦
        openSiteObject B S hS Y V.1) (fun V ↦ openSiteObjectHom B S hS Y V.1) ∈
      BigFppfOver.topology B S hS Y := by
  refine BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS _
    (fun V ↦ inferInstanceAs (AlgebraicGeometry.IsOpenImmersion V.1.ι)) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj Y).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  refine ⟨⟨(U : ((BigFppfOver.toScheme B S hS).obj Y).Opens), hU.isCompact⟩, ?_⟩
  change x ∈ Set.range (Scheme.Opens.ι (U : ((BigFppfOver.toScheme B S hS).obj Y).Opens)).base
  rw [Scheme.Opens.range_ι]
  exact hxU

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)

include hX in
/-- Two morphisms from `Y` to a sheaf are equal if their restrictions to the quasi-compact opens of
`Y` are. -/
theorem eq_of_compactOpens {Y : BigFppfOver B S hS} {a b : yoneda.obj Y ⟶ X}
    (h : ∀ V : ((BigFppfOver.toScheme B S hS).obj Y).CompactOpens,
      yoneda.map (openSiteObjectHom B S hS Y V.1) ≫ a = yoneda.map (openSiteObjectHom B S hS Y V.1)
        ≫ b) :
    a = b := by
  apply yonedaEquiv.injective
  refine (((isSheaf_iff_isSheaf_of_type _ X).mp hX) _
    (sieve_compactOpens_mem Y)).isSeparatedFor.ext fun Z f hf ↦ ?_
  obtain ⟨_, k, _, ⟨V⟩, rfl⟩ := hf
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, Functor.map_comp, Category.assoc,
    Category.assoc, h V]

include hX in
/-- Two members of a compatible family of points of a sheaf agree on a common refinement. -/
theorem map_comp_eq_of_comp_eq {T : BigFppfOver B S hS}
    (p : ∀ (W : BigFppfOver B S hS), CompactSpace ((BigFppfOver.toScheme B S hS).obj W) →
      (W ⟶ T) → (yoneda.obj W ⟶ X))
    (hp : ∀ (W W' : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
      (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) (h : W' ⟶ W) (w : W ⟶ T),
      p W' hW' (h ≫ w) = yoneda.map h ≫ p W hW w)
    {Z W W' : BigFppfOver B S hS} (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) {w : W ⟶ T} {w' : W' ⟶ T}
    {g : Z ⟶ W} {g' : Z ⟶ W'} (hg : g ≫ w = g' ≫ w') :
    yoneda.map g ≫ p W hW w = yoneda.map g' ≫ p W' hW' w' := by
  refine eq_of_compactOpens hX fun U ↦ ?_
  have hU := compactSpace_opensObject Z U
  simpa only [Functor.map_comp, Category.assoc] using
    (hp _ _ _ hU (openSiteObjectHom B S hS Z U.1 ≫ g) w).symm.trans <|
      (congrArg (p _ hU) (by rw [Category.assoc, Category.assoc, hg])).trans
        (hp _ _ _ hU (openSiteObjectHom B S hS Z U.1 ≫ g') w')

/-- If the restrictions of a point over `T` to the quasi-compact opens belong to a compatible
family, then so do those to all quasi-compact schemes over `T`. -/
theorem map_comp_eq_of_forall_compactOpens {T : BigFppfOver B S hS}
    (p : ∀ (W : BigFppfOver B S hS), CompactSpace ((BigFppfOver.toScheme B S hS).obj W) →
      (W ⟶ T) → (yoneda.obj W ⟶ X))
    (hp : ∀ (W W' : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
      (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) (h : W' ⟶ W) (w : W ⟶ T),
      p W' hW' (h ≫ w) = yoneda.map h ≫ p W hW w)
    (t : yoneda.obj T ⟶ X)
    (ht : ∀ V : ((BigFppfOver.toScheme B S hS).obj T).CompactOpens,
      yoneda.map (openSiteObjectHom B S hS T V.1) ≫ t =
        p _ (compactSpace_opensObject T V) (openSiteObjectHom B S hS T V.1))
    (W : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (w : W ⟶ T) : yoneda.map w ≫ t = p W hW w := by
  let c := Scheme.compactOpenFactorization hW ((BigFppfOver.toScheme B S hS).map w)
  have hc := compactSpace_opensObject T ⟨c.opens, c.isCompact_opens⟩
  have hι : yoneda.map (openSiteObjectHom B S hS T c.opens) ≫ t =
      p _ hc (openSiteObjectHom B S hS T c.opens) := ht ⟨c.opens, c.isCompact_opens⟩
  calc yoneda.map w ≫ t
      = yoneda.map (GradedAlgebraRestriction.factorHom w c ≫ openSiteObjectHom B S hS T c.opens) ≫
          t := by
        rw [GradedAlgebraRestriction.factorHom_ι]
    _ = yoneda.map (GradedAlgebraRestriction.factorHom w c) ≫
        p _ hc (openSiteObjectHom B S hS T c.opens) := by rw [Functor.map_comp, Category.assoc, hι]
    _ = p W hW (GradedAlgebraRestriction.factorHom w c ≫ openSiteObjectHom B S hS T c.opens) :=
        (hp _ _ hc hW _ _).symm
    _ = p W hW w := congrArg (p W hW) (GradedAlgebraRestriction.factorHom_ι w c)

include hX in
/-- A compatible family of points of a sheaf on the quasi-compact schemes over `T` comes from a
unique point over `T`. -/
theorem existsUnique_glue_compactSpace {T : BigFppfOver B S hS}
    (p : ∀ (W : BigFppfOver B S hS), CompactSpace ((BigFppfOver.toScheme B S hS).obj W) →
      (W ⟶ T) → (yoneda.obj W ⟶ X))
    (hp : ∀ (W W' : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
      (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) (h : W' ⟶ W) (w : W ⟶ T),
      p W' hW' (h ≫ w) = yoneda.map h ≫ p W hW w) :
    ∃! f : yoneda.obj T ⟶ X, ∀ (W : BigFppfOver B S hS)
      (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T),
      yoneda.map w ≫ f = p W hW w := by
  have hs := ((isSheaf_iff_isSheaf_of_type _ X).mp hX) _ (sieve_compactOpens_mem T)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hs
  obtain ⟨t, ht, -⟩ := hs (fun V ↦ yonedaEquiv (p _ (compactSpace_opensObject T V)
      (openSiteObjectHom B S hS T V.1))) fun V V' Z gi gj hg ↦ by
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    congr 1
    exact map_comp_eq_of_comp_eq hX p hp _ _ hg
  have hfac := map_comp_eq_of_forall_compactOpens p hp (yonedaEquiv.symm t) fun V ↦
    yonedaEquiv.injective (by rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact ht V)
  refine ⟨yonedaEquiv.symm t, hfac, fun f hf ↦ eq_of_compactOpens hX fun V ↦ ?_⟩
  rw [hf _ (compactSpace_opensObject T V), hfac _ (compactSpace_opensObject T V)]

/-! ### The functor of quadruples -/

namespace GradedAlgebraRestriction

variable {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

/-- **Stacks 084A.**  The limit of the functor of quadruples over the quasi-compact schemes over
`T`. -/
abbrev quadrupleFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) :=
  SiteQcExtension.functor ρ.functor

/-- The compatible family that belongs to an element of the limit with its point of `X`. -/
def limPointToQc {T : BigFppfOver B S hS} (ξ : LimPoint ρ T) : SiteQcExtension ρ.functor T where
  val W hW w := ⟨yoneda.map w ≫ ξ.point, ξ.val W hW w⟩
  compat W W' hW hW' h w := Sigma.ext rfl (heq_of_eq (ξ.compat W W' hW hW' h w))

include hX in
/-- The points of `X` of a compatible family come from a unique point over `T`. -/
theorem existsUnique_point {T : BigFppfOver B S hS} (s : SiteQcExtension ρ.functor T) :
    ∃! f : yoneda.obj T ⟶ X, ∀ (W : BigFppfOver B S hS)
      (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T),
      yoneda.map w ≫ f = GradedAlgebraPoints.F.point r (s.val W hW w) :=
  existsUnique_glue_compactSpace hX (fun W hW w ↦ GradedAlgebraPoints.F.point r (s.val W hW w))
    fun W W' hW hW' h w ↦ (congrArg (GradedAlgebraPoints.F.point r)
      (s.compat W W' hW hW' h w)).symm

/-- The point of `X` that belongs to a compatible family. -/
def qcPoint {T : BigFppfOver B S hS} (s : SiteQcExtension ρ.functor T) : yoneda.obj T ⟶ X :=
  (ρ.existsUnique_point hX s).choose

/-- The restriction of `qcPoint` along `w` is the point of the value at `w`. -/
theorem map_comp_qcPoint {T : BigFppfOver B S hS} (s : SiteQcExtension ρ.functor T)
    (W : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (w : W ⟶ T) :
    yoneda.map w ≫ ρ.qcPoint hX s = GradedAlgebraPoints.F.point r (s.val W hW w) :=
  (ρ.existsUnique_point hX s).choose_spec.1 W hW w

/-- The element of the limit, with its point of `X`, that belongs to a compatible family. -/
def qcToLimPoint {T : BigFppfOver B S hS} (s : SiteQcExtension ρ.functor T) : LimPoint ρ T where
  point := ρ.qcPoint hX s
  val W hW w := cast (congrArg (GradedAlgebraPoints.F.fibre r W)
    (ρ.map_comp_qcPoint hX s W hW w).symm) (s.val W hW w : r.F W).2
  compat W W' hW hW' h w := by
    have e1 := GradedAlgebraPoints.F.mk_cast r W (ρ.map_comp_qcPoint hX s W hW w).symm
      (s.val W hW w : r.F W).2
    have e2 := GradedAlgebraPoints.F.mk_cast r W' (ρ.map_comp_qcPoint hX s W' hW' (h ≫ w)).symm
      (s.val W' hW' (h ≫ w) : r.F W').2
    have key := (congrArg (ρ.FRestrict h) e1).trans ((s.compat W W' hW hW' h w).trans e2.symm)
    exact eq_of_heq (Sigma.mk.inj key).2

/-- For a sheaf `X`, the elements of the limit with their point of `X` are the compatible families.
-/
def limPointEquiv (T : BigFppfOver B S hS) : LimPoint ρ T ≃ SiteQcExtension ρ.functor T where
  toFun := ρ.limPointToQc
  invFun := ρ.qcToLimPoint hX
  left_inv ξ := by
    have hp : ρ.qcPoint hX (ρ.limPointToQc ξ) = ξ.point :=
      ((ρ.existsUnique_point hX (ρ.limPointToQc ξ)).unique
        (ρ.map_comp_qcPoint hX _) fun _ _ _ ↦ rfl)
    exact LimPoint.ext' hp fun W hW w ↦ cast_heq _ _
  right_inv s := by
    ext W hW w
    exact GradedAlgebraPoints.F.mk_cast r W (ρ.map_comp_qcPoint hX s W hW w).symm _

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
