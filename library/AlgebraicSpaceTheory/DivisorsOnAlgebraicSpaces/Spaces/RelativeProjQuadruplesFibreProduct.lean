/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesFibreProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesFunctor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesLimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.SheavesOfModules.EvaluationZero
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistChartBridge.ClassifyingOverBase
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic

/-!
# The base change of the functor of quadruples is a relative Proj

Let `g : Z ⟶ X` be a point such that the relative Proj of `g^*𝒜` lies in the site.  Then the
morphisms `T ⟶ Proj_Z(g^*𝒜)` are the pairs of a morphism `t : T ⟶ Z` and an element of the limit of
the sets `F(W)` over `g ∘ t`.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.projObj`: the relative Proj of `g^*𝒜`, as an
  object of the site.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.projEquiv`: the bijection.

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.projPoint_comp`: the bijection is natural in
  `T`.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The inverse of `fibreToF` -/

section Inverse

variable {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

/-- A quadruple of `g^*𝒜` over `t : T ⟶ Z`, as an element of `F(T)` over `f = g ∘ t`: the inverse of
`fibreToF`. -/
def fibreOfF {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (ζ : F (r.algebra Z g) ((BigFppfOver.toScheme B S hS).obj T))
    (hζ : ζ.1 = (BigFppfOver.toScheme B S hS).map t) : GradedAlgebraPoints.F.fibre r T f :=
  (F.algebraTransport (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf)
    (F.baseChangeDownQ ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g) (𝟙 _)
      (cast (congrArg (fun k ↦ Quot (UnionRel (f := k) (A := r.algebra Z g))) hζ) ζ.2))).2

/-- The map `fibreOfF` is a right inverse of `fibreToF`. -/
theorem fibreToF_fibreOfF {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (ζ : F (r.algebra Z g) ((BigFppfOver.toScheme B S hS).obj T))
    (hζ : ζ.1 = (BigFppfOver.toScheme B S hS).map t) :
    ρ.fibreToF g t f hf (ρ.fibreOfF g t f hf ζ hζ) = ζ := by
  obtain ⟨k, c⟩ := ζ
  obtain rfl : k = (BigFppfOver.toScheme B S hS).map t := hζ
  change F.baseChangeUp _ _ ((F.algebraTransportEquiv _ _ _).symm
    (F.algebraTransportEquiv _ _ _ (F.baseChangeDownQ _ _ (𝟙 _) c))) = _
  rw [Equiv.symm_apply_apply]
  exact F.baseChangeUp_baseChangeDownQ _ _ (𝟙 _) c

/-- The map `fibreOfF` is a left inverse of `fibreToF`. -/
theorem fibreOfF_fibreToF {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f) (q : GradedAlgebraPoints.F.fibre r T f) :
    ρ.fibreOfF g t f hf (ρ.fibreToF g t f hf q) rfl = q :=
  ρ.fibreToF_injective g t f hf (ρ.fibreToF_fibreOfF g t f hf _ rfl)

/-- Equal arguments have equal images under `fibreOfF`. -/
theorem fibreOfF_heq {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) {t t' : T ⟶ Z}
    {f f' : yoneda.obj T ⟶ X} (hf : yoneda.map t ≫ g = f) (hf' : yoneda.map t' ≫ g = f')
    {ζ ζ' : F (r.algebra Z g) ((BigFppfOver.toScheme B S hS).obj T)}
    (hζ : ζ.1 = (BigFppfOver.toScheme B S hS).map t)
    (hζ' : ζ'.1 = (BigFppfOver.toScheme B S hS).map t') (ht : t = t') (hff : f = f')
    (hζζ : ζ = ζ') : HEq (ρ.fibreOfF g t f hf ζ hζ) (ρ.fibreOfF g t' f' hf' ζ' hζ') := by
  subst ht hff hζζ
  rfl

/-- Equal morphisms `w` give equal values of an element of the limit, seen as quadruples of `g^*𝒜`.
-/
theorem fibreToF_val_congr {Z T W : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ξ : LimPoint ρ T) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    {w w' : W ⟶ T} (hww : w = w') (hf : yoneda.map (w ≫ t) ≫ g = yoneda.map w ≫ ξ.point)
    (hf' : yoneda.map (w' ≫ t) ≫ g = yoneda.map w' ≫ ξ.point) :
    ρ.fibreToF g (w ≫ t) _ hf (ξ.val W hW w) = ρ.fibreToF g (w' ≫ t) _ hf' (ξ.val W hW w') := by
  subst hww
  rfl

end Inverse

/-! ### The structure morphism of the relative Proj -/

/-- On a quasi-compact scheme, the class of a quadruple is its image in the limit. -/
private theorem limEquiv_symm_eq_toLim {Z : Scheme.{u}} (A : SheafGradedAlgebra Z)
    (T : Scheme.{u}) (hT : CompactSpace T) (ξ : F (situationAlgebra A) T) :
    (F.limEquiv (situationAlgebra A) T hT).symm ξ =
      DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.toLim A ξ :=
  rfl

/-- The value at `w` of the quadruple of a morphism `k : T ⟶ Proj(A)` lies over the composite of
`w`, `k` and the structure morphism. -/
theorem homEquiv_val_fst {Y : Scheme.{u}} (A : SheafGradedAlgebra Y) {T : Scheme.{u}}
    (k : T ⟶ (relativeProj A).scheme) (W : Scheme.{u}) (hW : CompactSpace W) (w : W ⟶ T) :
    (((relativeProjRepresentableByFunctor A).homEquiv k).val W hW w).1 =
      w ≫ k ≫ (relativeProj A).toBase := by
  set R := relativeProjRepresentableByFunctor A
  have h1 : (R.homEquiv k).val W hW w = (R.homEquiv (w ≫ k)).val W hW (𝟙 W) := by
    rw [R.homEquiv_comp]
    exact congrArg ((R.homEquiv k).val W hW) (Category.id_comp w).symm
  have h2 : DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.toLim A
      ((R.homEquiv (w ≫ k)).val W hW (𝟙 W)) = R.homEquiv (w ≫ k) :=
    (limEquiv_symm_eq_toLim A W hW _).symm.trans
      ((F.limEquiv (situationAlgebra A) W hW).symm_apply_apply (R.homEquiv (w ≫ k)))
  calc ((R.homEquiv k).val W hW w).1 = ((R.homEquiv (w ≫ k)).val W hW (𝟙 W)).1 :=
        congrArg Sigma.fst h1
    _ = R.homEquiv.symm (R.homEquiv (w ≫ k)) ≫ (relativeProj A).toBase :=
        (DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.homEquiv_symm_toLim_comp_toBase
          A ((R.homEquiv (w ≫ k)).val W hW (𝟙 W))).symm.trans
          (congrArg (fun z ↦ R.homEquiv.symm z ≫ (relativeProj A).toBase) h2)
    _ = w ≫ k ≫ (relativeProj A).toBase := by
        rw [Equiv.symm_apply_apply, Category.assoc]

/-! ### The relative Proj of a scheme point as an object of the site -/

variable (Â : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
  SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T))

/-- The relative Proj of `g^*𝒜`, as an object of the site. -/
def projObj {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) : BigFppfOver B S hS :=
  siteObject B S hS hc ((relativeProj (Â Z g)).toBase ≫ B.inclusion.map Z.hom)

/-- The scheme of `projObj Â g hc` is the relative Proj of `g^*𝒜`. -/
@[simp] theorem toScheme_obj_projObj {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) :
    (BigFppfOver.toScheme B S hS).obj (projObj Â g hc) = (relativeProj (Â Z g)).scheme := rfl

/-- The structure morphism `Proj_Z(g^*𝒜) ⟶ Z`, as a morphism of the site. -/
def projHom {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) : projObj Â g hc ⟶ Z :=
  Over.homMk (ObjectProperty.homMk (relativeProj (Â Z g)).toBase)
    (by apply ObjectProperty.hom_ext; rfl)

/-- The morphism of schemes of `projHom Â g hc` is the structure morphism of the relative Proj. -/
@[simp] theorem toScheme_map_projHom {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) :
    (BigFppfOver.toScheme B S hS).map (projHom Â g hc) = (relativeProj (Â Z g)).toBase := rfl

/-! ### The two directions -/

variable {Â} (ρ : GradedAlgebraRestriction (GradedAlgebraPoints.ofQuasicoherentFamily Â))

/-- The element of the limit over `g ∘ t` that belongs to compatible quadruples of `g^*𝒜` over `t`
on the quasi-compact schemes over `T`. -/
def limPointOfQc {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ζ : Scheme.QcExtension (F.functor (situationAlgebra (Â Z g)))
      ((BigFppfOver.toScheme B S hS).obj T))
    (hζ : ∀ (W : Scheme.{u}) (hW : CompactSpace W)
      (w : W ⟶ (BigFppfOver.toScheme B S hS).obj T),
      (ζ.val W hW w).1 = w ≫ (BigFppfOver.toScheme B S hS).map t) : LimPoint ρ T where
  point := yoneda.map t ≫ g
  val _ hW w := ρ.fibreOfF g (w ≫ t) _ rfl (ζ.val _ hW ((BigFppfOver.toScheme B S hS).map w))
    (hζ _ hW _)
  compat _ _ hW hW' h w :=
    ρ.fibreToF_injective g ((h ≫ w) ≫ t) (yoneda.map (h ≫ w) ≫ yoneda.map t ≫ g) rfl <|
      (ρ.fibreToF_fibreRestrict g (w ≫ t) h (yoneda.map w ≫ yoneda.map t ≫ g)
        (yoneda.map (h ≫ w) ≫ yoneda.map t ≫ g) rfl rfl rfl _).trans
        ((congrArg (F.pullback ((BigFppfOver.toScheme B S hS).map h))
          (ρ.fibreToF_fibreOfF g (w ≫ t) _ rfl _ (hζ _ hW _))).trans
          ((ζ.compat _ _ hW hW' _ _).trans (ρ.fibreToF_fibreOfF g ((h ≫ w) ≫ t) _ rfl _
            (hζ _ hW' _)).symm))

/-- The inclusion of open subschemes of `T`, as a morphism of the site. -/
def opensObjectHomOfLE (T : BigFppfOver B S hS)
    {V V' : ((BigFppfOver.toScheme B S hS).obj T).Opens} (h : V ≤ V') :
    openSiteObject B S hS T V ⟶ openSiteObject B S hS T V' :=
  Over.homMk (ObjectProperty.homMk (((BigFppfOver.toScheme B S hS).obj T).homOfLE h))
    (by
      apply ObjectProperty.hom_ext
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ B.inclusion.map T.hom) (Scheme.homOfLE_ι _ h)))

/-- The inclusion of `V` in `V'`, followed by that of `V'` in `T`, is the inclusion of `V` in `T`.
-/
theorem opensObjectHomOfLE_ι (T : BigFppfOver B S hS)
    {V V' : ((BigFppfOver.toScheme B S hS).obj T).Opens} (h : V ≤ V') :
    opensObjectHomOfLE T h ≫ openSiteObjectHom B S hS T V' = openSiteObjectHom B S hS T V :=
  BigFppfOver.map_toScheme_injective B S hS (Scheme.homOfLE_ι _ h)

/-- The quadruples of `g^*𝒜` on the quasi-compact opens of `T` that belong to an element of the
limit over `g ∘ t`. -/
def qcOpenOfLimPoint {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ξ : LimPoint ρ T) (hξ : ξ.point = yoneda.map t ≫ g) :
    Scheme.QcOpenExtension (F.functor (situationAlgebra (Â Z g)))
      ((BigFppfOver.toScheme B S hS).obj T) where
  val V hV := ρ.fibreToF g (openSiteObjectHom B S hS T V ≫ t) _ (by rw [hξ]; rfl)
    (ξ.val (openSiteObject B S hS T V) (isCompact_iff_compactSpace.mp hV)
      (openSiteObjectHom B S hS T V))
  compat V V' hV hV' h :=
    (ρ.fibreToF_fibreRestrict g (openSiteObjectHom B S hS T V ≫ t) (opensObjectHomOfLE T h)
      (yoneda.map (openSiteObjectHom B S hS T V) ≫ ξ.point)
      (yoneda.map (opensObjectHomOfLE T h ≫ openSiteObjectHom B S hS T V) ≫ ξ.point)
      (by rw [hξ]; rfl) rfl (by rw [hξ]; rfl) _).symm.trans
      ((congrArg (ρ.fibreToF g (opensObjectHomOfLE T h ≫ openSiteObjectHom B S hS T V ≫ t)
        (yoneda.map (opensObjectHomOfLE T h ≫ openSiteObjectHom B S hS T V) ≫ ξ.point)
        (by rw [hξ]; rfl)) (ξ.compat _ _ _ _ _ _)).trans
        (ρ.fibreToF_val_congr g t ξ _ (opensObjectHomOfLE_ι T h) _ _))

/-- The quadruples of `g^*𝒜` on the quasi-compact schemes over `T` that belong to an element of the
limit over `g ∘ t`. -/
def qcOfLimPoint {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ξ : LimPoint ρ T) (hξ : ξ.point = yoneda.map t ≫ g) :
    Scheme.QcExtension (F.functor (situationAlgebra (Â Z g)))
      ((BigFppfOver.toScheme B S hS).obj T) :=
  (Scheme.QcExtension.equivQcOpen _ _).symm (ρ.qcOpenOfLimPoint g t ξ hξ)

/-- The factor of a morphism `w : W ⟶ T` through an open of `T`, as a morphism of the site. -/
def factorHom {T W : BigFppfOver B S hS} (w : W ⟶ T)
    (c : Scheme.CompactOpenFactorization ((BigFppfOver.toScheme B S hS).map w)) :
    W ⟶ openSiteObject B S hS T c.opens :=
  Over.homMk (ObjectProperty.homMk c.hom) (by
    apply ObjectProperty.hom_ext
    change c.hom ≫ c.opens.ι ≫ B.inclusion.map T.hom = B.inclusion.map W.hom
    rw [← Category.assoc, c.fac]
    exact congrArg B.inclusion.map (Over.w w))

/-- The morphism `factorHom w c`, followed by the inclusion of the open, is `w`. -/
theorem factorHom_ι {T W : BigFppfOver B S hS} (w : W ⟶ T)
    (c : Scheme.CompactOpenFactorization ((BigFppfOver.toScheme B S hS).map w)) :
    factorHom w c ≫ openSiteObjectHom B S hS T c.opens = w :=
  BigFppfOver.map_toScheme_injective B S hS c.fac

/-- The value of `qcOfLimPoint` at `w : W ⟶ T` is the image under `fibreToF` of the value at `w`. -/
theorem qcOfLimPoint_val {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ξ : LimPoint ρ T) (hξ : ξ.point = yoneda.map t ≫ g) (W : BigFppfOver B S hS)
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T) :
    (ρ.qcOfLimPoint g t ξ hξ).val _ hW ((BigFppfOver.toScheme B S hS).map w) =
      ρ.fibreToF g (w ≫ t) _ (by rw [hξ]; rfl) (ξ.val W hW w) := by
  set c := Scheme.compactOpenFactorization hW ((BigFppfOver.toScheme B S hS).map w)
  change F.pullback c.hom (ρ.qcOpenOfLimPoint g t ξ hξ |>.val c.opens c.isCompact_opens) = _
  exact (ρ.fibreToF_fibreRestrict g (openSiteObjectHom B S hS T c.opens ≫ t) (factorHom w c)
      (yoneda.map (openSiteObjectHom B S hS T c.opens) ≫ ξ.point)
      (yoneda.map (factorHom w c ≫ openSiteObjectHom B S hS T c.opens) ≫ ξ.point)
      (by rw [hξ]; rfl) rfl (by rw [hξ]; rfl) _).symm.trans
      ((congrArg (ρ.fibreToF g (factorHom w c ≫ openSiteObjectHom B S hS T c.opens ≫ t)
        (yoneda.map (factorHom w c ≫ openSiteObjectHom B S hS T c.opens) ≫ ξ.point)
        (by rw [hξ]; rfl)) (ξ.compat _ _ _ _ _ _)).trans
        (ρ.fibreToF_val_congr g t ξ _ (factorHom_ι w c) _ _))

/-- The values of `qcOfLimPoint` lie over `t`. -/
theorem qcOfLimPoint_val_fst {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (ξ : LimPoint ρ T) (hξ : ξ.point = yoneda.map t ≫ g) (W : Scheme.{u}) (hW : CompactSpace W)
    (w : W ⟶ (BigFppfOver.toScheme B S hS).obj T) :
    ((ρ.qcOfLimPoint g t ξ hξ).val W hW w).1 = w ≫ (BigFppfOver.toScheme B S hS).map t := by
  set c := Scheme.compactOpenFactorization hW w
  change c.hom ≫ c.opens.ι ≫ (BigFppfOver.toScheme B S hS).map t = _
  rw [← Category.assoc, c.fac]

/-! ### The bijection -/

/-- The bijection between the morphisms to the relative Proj of a scheme and the quadruples
([Stacks, Tag 01NZ]) and its inverse compose to the identity on values. -/
private theorem homEquiv_homEquiv_symm_val {Y : Scheme.{u}} (A : SheafGradedAlgebra Y)
    {T : Scheme.{u}} (q : Scheme.QcExtension (F.functor (situationAlgebra A)) T) (W : Scheme.{u})
    (hW : CompactSpace W) (w : W ⟶ T) :
    ((relativeProjRepresentableByFunctor A).homEquiv
      ((relativeProjRepresentableByFunctor A).homEquiv.symm q)).val W hW w =
        q.val W hW w :=
  congrArg (fun z : Scheme.QcExtension _ T ↦ z.val W hW w) (Equiv.apply_symm_apply _ _)

/-- The morphism `T ⟶ Proj_Z(g^*𝒜)` that belongs to an element of the limit over `g ∘ t` lies over
`t`. -/
theorem homEquiv_symm_qcOfLimPoint_comp_toBase {Z T : BigFppfOver B S hS}
    (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z) (ξ : LimPoint ρ T) (hξ : ξ.point = yoneda.map t ≫ g) :
    (relativeProjRepresentableByFunctor (Â Z g)).homEquiv.symm
        (ρ.qcOfLimPoint g t ξ hξ) ≫ (relativeProj (Â Z g)).toBase =
      (BigFppfOver.toScheme B S hS).map t := by
  set R := relativeProjRepresentableByFunctor (Â Z g)
  obtain ⟨φ, -, huniq⟩ := Scheme.existsUnique_hom_of_compatible_compactOpens
    ((BigFppfOver.toScheme B S hS).obj T)
    (fun V _ ↦ V.ι ≫ (BigFppfOver.toScheme B S hS).map t)
    (fun V W _ _ h ↦ by rw [← Category.assoc, Scheme.homOfLE_ι])
  refine (huniq _ fun V hV ↦ ?_).trans (huniq _ fun V hV ↦ rfl).symm
  have h1 := homEquiv_val_fst (Â Z g) (R.homEquiv.symm (ρ.qcOfLimPoint g t ξ hξ)) V.toScheme
    (isCompact_iff_compactSpace.mp hV) V.ι
  have h2 := ρ.qcOfLimPoint_val_fst g t ξ hξ V.toScheme (isCompact_iff_compactSpace.mp hV) V.ι
  exact h1.symm.trans ((congrArg Sigma.fst (homEquiv_homEquiv_symm_val (Â Z g) _ _
    (isCompact_iff_compactSpace.mp hV) _)).trans h2)

/-- The element of the limit that belongs to a morphism `s : T ⟶ Proj_Z(g^*𝒜)`. -/
def projPoint {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (s : T ⟶ projObj Â g hc) : LimPoint ρ T :=
  ρ.limPointOfQc g (s ≫ projHom Â g hc)
    ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv
      ((BigFppfOver.toScheme B S hS).map s))
    (fun W hW w ↦ homEquiv_val_fst _ _ W hW w)

/-- The point of `X` that belongs to `projPoint g hc s` is the composite of `s`, the structure
morphism and `g`. -/
@[simp] theorem projPoint_point {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (s : T ⟶ projObj Â g hc) :
    (ρ.projPoint g hc s).point = yoneda.map (s ≫ projHom Â g hc) ≫ g := rfl

/-- The morphism `T ⟶ Proj_Z(g^*𝒜)` that belongs to an element of the limit over `g ∘ t`. -/
def projHomOf {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (t : T ⟶ Z) (ξ : LimPoint ρ T)
    (hξ : ξ.point = yoneda.map t ≫ g) : T ⟶ projObj Â g hc :=
  BigFppfOver.homMk B S hS hc _
    ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv.symm
      (ρ.qcOfLimPoint g t ξ hξ))
    (by
      rw [← Category.assoc, ρ.homEquiv_symm_qcOfLimPoint_comp_toBase]
      exact (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w t)))

/-- The morphism `projHomOf g hc t ξ hξ` lies over `t`. -/
theorem projHomOf_comp_projHom {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (t : T ⟶ Z) (ξ : LimPoint ρ T)
    (hξ : ξ.point = yoneda.map t ≫ g) : ρ.projHomOf g hc t ξ hξ ≫ projHom Â g hc = t :=
  BigFppfOver.map_toScheme_injective B S hS (ρ.homEquiv_symm_qcOfLimPoint_comp_toBase g t ξ hξ)

/-- The map `projHomOf` is a left inverse of `projPoint`. -/
theorem projHomOf_projPoint {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (s : T ⟶ projObj Â g hc) :
    ρ.projHomOf g hc (s ≫ projHom Â g hc) (ρ.projPoint g hc s) rfl = s := by
  apply BigFppfOver.map_toScheme_injective B S hS
  refine (Equiv.symm_apply_eq _).mpr ?_
  refine ((Scheme.QcExtension.equivQcOpen _ _).symm_apply_eq).mpr ?_
  ext V hV
  exact ρ.fibreToF_fibreOfF g (openSiteObjectHom B S hS T V ≫ s ≫ projHom Â g hc) _ rfl _
    (homEquiv_val_fst _ _ _ _ _)

/-- The map `projHomOf` is a right inverse of `projPoint`. -/
theorem projPoint_projHomOf {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (t : T ⟶ Z) (ξ : LimPoint ρ T)
    (hξ : ξ.point = yoneda.map t ≫ g) : ρ.projPoint g hc (ρ.projHomOf g hc t ξ hξ) = ξ := by
  have ht := ρ.projHomOf_comp_projHom g hc t ξ hξ
  apply LimPoint.ext'
  · rw [projPoint_point, ht, hξ]
  · intro W hW w
    have hval : ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv
        ((BigFppfOver.toScheme B S hS).map (ρ.projHomOf g hc t ξ hξ))).val _ hW
          ((BigFppfOver.toScheme B S hS).map w) =
        ρ.fibreToF g (w ≫ t) (yoneda.map w ≫ ξ.point) (by rw [hξ]; rfl) (ξ.val W hW w) :=
      (homEquiv_homEquiv_symm_val (Â Z g) (ρ.qcOfLimPoint g t ξ hξ) _ hW _).trans
        (ρ.qcOfLimPoint_val g t ξ hξ W hW w)
    have hw1 : w ≫ ρ.projHomOf g hc t ξ hξ ≫ projHom Â g hc = w ≫ t := by rw [ht]
    have hw2 : yoneda.map w ≫ yoneda.map (ρ.projHomOf g hc t ξ hξ ≫ projHom Â g hc) ≫ g =
        yoneda.map w ≫ ξ.point := by rw [ht, hξ]
    exact (ρ.fibreOfF_heq g rfl (by rw [hξ]; rfl) (homEquiv_val_fst _ _ _ _ _)
      rfl hw1 hw2 hval).trans
      (heq_of_eq (ρ.fibreOfF_fibreToF g (w ≫ t) _ _ (ξ.val W hW w)))

/-- The morphisms `T ⟶ Proj_Z(g^*𝒜)` are the pairs of a morphism `t : T ⟶ Z` and an element of the
limit over `g ∘ t`. -/
def projEquiv {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) (T : BigFppfOver B S hS) :
    (T ⟶ projObj Â g hc) ≃
      {p : (T ⟶ Z) × LimPoint ρ T // p.2.point = yoneda.map p.1 ≫ g} where
  toFun s := ⟨(s ≫ projHom Â g hc, ρ.projPoint g hc s), rfl⟩
  invFun p := ρ.projHomOf g hc p.1.1 p.1.2 p.2
  left_inv s := ρ.projHomOf_projPoint g hc s
  right_inv p := Subtype.ext (Prod.ext (ρ.projHomOf_comp_projHom g hc p.1.1 p.1.2 p.2)
    (ρ.projPoint_projHomOf g hc p.1.1 p.1.2 p.2))

/-- The value of `projEquiv`. -/
@[simp] theorem projEquiv_apply {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) {T : BigFppfOver B S hS}
    (s : T ⟶ projObj Â g hc) :
    (ρ.projEquiv g hc T s).1 = (s ≫ projHom Â g hc, ρ.projPoint g hc s) := rfl

/-- The map `projPoint` commutes with restriction along `u : T' ⟶ T`. -/
theorem projPoint_comp {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (hc : B.Contains (relativeProj (Â Z g)).scheme) {T T' : BigFppfOver B S hS} (u : T' ⟶ T)
    (s : T ⟶ projObj Â g hc) :
    ρ.projPoint g hc (u ≫ s) = (ρ.projPoint g hc s).restrict u := by
  refine LimPoint.ext' rfl fun W hW w ↦ ?_
  refine ρ.fibreOfF_heq g _ _ (homEquiv_val_fst _ _ _ _ _) (homEquiv_val_fst _ _ _ _ _) rfl rfl ?_
  exact congrArg (fun z : Scheme.QcExtension (F.functor (situationAlgebra (Â Z g)))
      ((BigFppfOver.toScheme B S hS).obj T') ↦ z.val _ hW ((BigFppfOver.toScheme B S hS).map w))
    ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv_comp
      ((BigFppfOver.toScheme B S hS).map u)
      ((BigFppfOver.toScheme B S hS).map s :
        (BigFppfOver.toScheme B S hS).obj T ⟶ (relativeProj (Â Z g)).scheme))

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
