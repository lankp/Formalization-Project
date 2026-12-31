/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionKerIdealFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctionsPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleNeighborhoodBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackEtaleLocalRing
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# The kernel of the stalk map of a closed immersion

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces with ideal `ℐ`, and let `z̄` be a
geometric point of `Z` with image `x̄`. The kernel of `(𝒪_X)_{x̄} ⟶ (𝒪_Z)_{z̄}` annihilates the
stalk at `x̄` of every `𝒪_X`-module that `ℐ` annihilates.

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C} (Φ : J.Point.{w}) (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (M : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}))

/-- Let `a` be an element of the stalk of a presheaf of rings and `m` an element of the stalk of a
presheaf of modules. Then `a • m = 0` if for all representatives `s` of `a` and `t` of `m` on one
neighbourhood the section `s • t` is zero on a smaller neighbourhood. -/
theorem smul_eq_zero_of_exists_refinement (a : ringFiber Φ O) (m : moduleFiber Φ O M)
    (h : ∀ (V : C) (x : Φ.fiber.obj V) (s : O.obj (op V)) (t : M.obj (op V)),
      ringGerm Φ O V x s = a → germ Φ O M V x t = m →
        ∃ (W : C) (c : W ⟶ V) (y : Φ.fiber.obj W), Φ.fiber.map c y = x ∧
          M.restrictₛₗ c.op (s • t) = 0) :
    a • m = 0 := by
  obtain ⟨V₁, x₁, s₁, hs₁⟩ := ringGerm_jointly_surjective (Φ := Φ) (O := O) a
  obtain ⟨V₂, x₂, t₂, ht₂⟩ := germ_jointly_surjective (Φ := Φ) (O := O) (M := M) m
  obtain ⟨V, x, u, v, hu, hv⟩ := exists_common_nbhd (Φ := Φ) x₁ x₂
  have hs : ringGerm Φ O V x (O.map u.op s₁) = a := by
    rw [← ringGerm_w, hu, hs₁]
  have ht : germ Φ O M V x (M.restrictₛₗ v.op t₂) = m := by
    rw [← germ_w, hv, ht₂]
  obtain ⟨W, c, y, hy, hzero⟩ := h V x (O.map u.op s₁) (M.restrictₛₗ v.op t₂) hs ht
  rw [← hs, ← ht, ← germ_smul (Φ := Φ) (O := O) (M := M) V x (O.map u.op s₁)
    (M.restrictₛₗ v.op t₂), ← hy, germ_w, hzero, map_zero]

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- A function on an étale chart `V` of `X` lies in the ideal of `Z` if and only if its pullback to
`Z ×_X V` is zero. -/
theorem mem_kerIdeal_structureSharp_iff (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (V : SmallEtale B S hS X.1)
    (s : (structureRingSheaf B S hS X).obj.obj (op V)) :
    s ∈ (SheafOfModules.kerIdeal (structureSharp B S hS i)).obj (op V) ↔
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hi.snd V.1.hom)).op).hom s = 0 := by
  rw [SheafOfModules.mem_kerIdeal, ker_structureSharp_eq B S hS i hi V, RingHom.mem_ker,
    chartPullbackRingHom_chartBaseChangeArrow]
  exact Iff.rfl

/-- The homomorphism `(𝒪_X)_{x̄} ⟶ (𝒪_Z)_{z̄}` maps the germ of a function on an étale chart `V` to
the germ of its pullback to `Z ×_X V`. -/
theorem smallEtaleStalkPullbackRingMap_germ_baseChange (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (z : GeometricPoint B S hS Z.1)
    (V : SmallEtale B S hS X.1)
    (q : GeometricFiber B S hS X.1 (geometricPointMap i.hom z) V)
    (s : (structurePresheaf B S hS X.1).obj (op V)) :
    smallEtaleStalkPullbackRingMap B S hS i z
        ((etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2).toPresheafFiber V q
          (smallEtaleRingedTopos B S hS X).O.obj s) =
      (etaleSitePoint B S hS Z.1 z Z.2).toPresheafFiber
        ((smallBaseChange B S hS i hi).obj V) (smallBaseChangeFiberInv B S hS i hi z V q)
        (structurePresheaf B S hS Z.1)
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hi.snd V.1.hom)).op s) :=
  smallEtaleStalkPullbackRingMap_toPresheafFiber B S hS i z
    (baseChangeChartDiagram B S hS i hi V) (smallBaseChangeFiberInv B S hS i hi z V q) q
    (congrArg Subtype.val
      (smallBaseChangeFiberMap_smallBaseChangeFiberInv B S hS i hi z V q)) s

/-- The pullback of functions along a composite is the composite of the pullbacks. -/
theorem gamma_toScheme_comp {T₁ T₂ T₃ : BigFppfOver B S hS} (m : T₁ ⟶ T₂) (n : T₂ ⟶ T₃)
    (t : Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj T₃))) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op).hom
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map n).op).hom t) =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (m ≫ n)).op).hom t := by
  rw [Functor.map_comp, op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply]

/-- The pullback of functions along `Z ×_X V ⟶ V` is natural in the chart `V`. -/
theorem gamma_snd_naturality (i : Z ⟶ X) (hi : yoneda.relativelyRepresentable i.hom)
    {V W : SmallEtale B S hS X.1} (c : W ⟶ V)
    (s : (smallEtaleRingedTopos B S hS X).O.obj.obj (op V)) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hi.snd W.1.hom)).op).hom
        ((smallEtaleRingedTopos B S hS X).O.obj.map c.op s) =
      (structurePresheaf B S hS Z.1).map ((smallBaseChange B S hS i hi).map c).op
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hi.snd V.1.hom)).op).hom s) :=
  (gamma_toScheme_comp B S hS (hi.snd W.1.hom) c.hom.left s).trans
    (((congrArg (fun g ↦ (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom s)
        (smallBaseChange_map_snd B S hS i hi c)).symm).trans
      (gamma_toScheme_comp B S hS ((smallBaseChange B S hS i hi).map c).hom.left
        (hi.snd V.1.hom) s).symm)

/-- The restriction of functions along a composite is the composite of the restrictions. -/
theorem structurePresheaf_map_comp_apply (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    {A₁ A₂ A₃ : SmallEtale B S hS F} (m : A₁ ⟶ A₂) (n : A₂ ⟶ A₃)
    (t : (structurePresheaf B S hS F).obj (op A₃)) :
    (structurePresheaf B S hS F).map (m ≫ n).op t =
      (structurePresheaf B S hS F).map m.op ((structurePresheaf B S hS F).map n.op t) := by
  rw [op_comp, Functor.map_comp, CategoryTheory.comp_apply]

/-- If a function restricts to zero along `n`, then it restricts to zero along `m ≫ n`. -/
theorem structurePresheaf_map_eq_zero_of_factor (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    {A₁ A₂ A₃ : SmallEtale B S hS F} (c : A₁ ⟶ A₃) (m : A₁ ⟶ A₂) (n : A₂ ⟶ A₃)
    (hc : c = m ≫ n) (t : (structurePresheaf B S hS F).obj (op A₃))
    (ht : (structurePresheaf B S hS F).map n.op t = 0) :
    (structurePresheaf B S hS F).map c.op t = 0 := by
  subst hc
  rw [structurePresheaf_map_comp_apply, ht, map_zero]

/-- Let `s` be a function on an étale neighbourhood `V` of `x̄` whose germ maps to zero in
`(𝒪_Z)_{z̄}`. On a smaller neighbourhood `s` lies in the ideal of `Z`. -/
theorem exists_pointed_refinement_mem_kerIdeal (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (z : GeometricPoint B S hS Z.1)
    (V : SmallEtale B S hS X.1)
    (q : GeometricFiber B S hS X.1 (geometricPointMap i.hom z) V)
    (s : (smallEtaleRingedTopos B S hS X).O.obj.obj (op V))
    (hs : smallEtaleStalkPullbackRingMap B S hS i z
      ((etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2).toPresheafFiber V q
        (smallEtaleRingedTopos B S hS X).O.obj s) = 0) :
    ∃ (V' : SmallEtale B S hS X.1) (c : V' ⟶ V)
      (q' : GeometricFiber B S hS X.1 (geometricPointMap i.hom z) V'),
      (geometricFiber B S hS X.1 (geometricPointMap i.hom z)).map c q' = q ∧
        (smallEtaleRingedTopos B S hS X).O.obj.map c.op s ∈
          (SheafOfModules.kerIdeal (structureSharp B S hS i)).obj (op V') := by
  let t := (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hi.rep.snd V.1.hom)).op).hom s
  obtain ⟨W, h, y, hy, heq⟩ := ((etaleSitePoint B S hS Z.1 z Z.2).toPresheafFiber_eq_iff'
    (P := structurePresheaf B S hS Z.1) ((smallBaseChange B S hS i hi.rep).obj V)
    (smallBaseChangeFiberInv B S hS i hi.rep z V q) t 0).1
      (((smallEtaleStalkPullbackRingMap_germ_baseChange B S hS i hi.rep z V q s).symm.trans
        hs).trans (map_zero _).symm)
  obtain ⟨V₀, ⟨k⟩⟩ := SmallEtaleNeighborhood.exists_baseChange_hom B S hS i hi z ⟨W, y.1, y.2⟩
  let hpt : (⟨W, y.1, y.2⟩ : SmallEtaleNeighborhood z) ⟶
      (SmallEtaleNeighborhood.baseChange B S hS i hi.rep z).obj ⟨V, q.1, q.2⟩ :=
    ⟨h, congrArg Subtype.val hy⟩
  obtain ⟨W₁, α, β, hab⟩ := SmallEtaleNeighborhood.exists_baseChange_factorization
    B S hS i hi z V₀ ⟨V, q.1, q.2⟩ (k ≫ hpt)
  have hfac : (smallBaseChange B S hS i hi.rep).map α.hom ≫ (k.hom ≫ h) =
      (smallBaseChange B S hS i hi.rep).map β.hom :=
    congrArg SmallEtaleNeighborhood.Hom.hom hab
  have ht : (structurePresheaf B S hS Z.1).map (k.hom ≫ h).op t = 0 :=
    structurePresheaf_map_eq_zero_of_factor B S hS Z.1 (k.hom ≫ h) k.hom h rfl _
      (heq.trans (map_zero _))
  exact ⟨W₁.chart, β.hom, ⟨W₁.point, W₁.point_comp⟩, Subtype.ext β.point_comp,
    (mem_kerIdeal_structureSharp_iff B S hS i hi.rep W₁.chart _).mpr
      ((gamma_snd_naturality B S hS i hi.rep β.hom s).trans
        (structurePresheaf_map_eq_zero_of_factor B S hS Z.1 _
          ((smallBaseChange B S hS i hi.rep).map α.hom) (k.hom ≫ h) hfac.symm _ ht))⟩

/-- Let `M` be an `𝒪_X`-module that the ideal of `Z` annihilates. The kernel of `(𝒪_X)_{x̄} ⟶
(𝒪_Z)_{z̄}` annihilates the stalk of `M` at `x̄`. -/
theorem smul_eq_zero_of_mem_ker_smallEtaleStalkPullbackRingMap (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (z : GeometricPoint B S hS Z.1)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : AnnihilatedByKerIdeal B S hS i M)
    (a : DCAG.ringFiber (etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2)
      (smallEtaleRingedTopos B S hS X).O.obj)
    (ha : a ∈ RingHom.ker (smallEtaleStalkPullbackRingMap B S hS i z))
    (m : (DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2)
        (smallEtaleRingedTopos B S hS X).O).obj M) :
    a • m = 0 := by
  refine DCAG.smul_eq_zero_of_exists_refinement
    (etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2)
    (smallEtaleRingedTopos B S hS X).O.obj M.val a m ?_
  intro V q s t hsa htm
  obtain ⟨V', c, q', hq', hmem⟩ := exists_pointed_refinement_mem_kerIdeal B S hS i hi z V q s
    ((congrArg (smallEtaleStalkPullbackRingMap B S hS i z) hsa).trans
      (RingHom.mem_ker.1 ha))
  exact ⟨V', c, q', hq',
    (PresheafOfModules.map_smul M.val c.op s t).trans (hM (op V') _ hmem _)⟩

end AlgebraicGeometry.Space

end
