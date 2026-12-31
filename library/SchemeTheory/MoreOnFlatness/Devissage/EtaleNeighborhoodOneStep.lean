/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/EtaleNeighborhoodOneStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germs.EtaleFibreSupportDimension
public import SchemeTheory.MoreOnFlatness.Devissage.ElementaryDevissage
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic

/-!
# One-step dévissages after elementary étale neighbourhoods

Let $f : X → S$ be locally of finite type, let $F$ be a quasi-coherent module of finite type on $X$
and let $x$ be a point of the support of $F$. Then the inverse image of $F$ on some elementary étale
neighbourhood of $x$ has a one-step dévissage over an elementary étale neighbourhood of $f(x)$.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension`: the dimension of
  the fibres of a smooth morphism with geometrically integral fibres
* `AlgebraicGeometry.exists_etaleNeighborhood_oneStepDevissageAt`

## References

* [Stacks Project, Tag 05H6](https://stacks.math.columbia.edu/tag/05H6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The fibres of a morphism over two equal points are isomorphic. -/
def fiberCongr {X S : Scheme.{u}} (f : X ⟶ S) {a b : S} (h : a = b) :
    f.fiber a ≅ f.fiber b := by
  cases h
  exact Iso.refl _

/-- The isomorphism of the fibres over two equal points commutes with the maps to the source. -/
theorem fiberCongr_hom_fiberι {X S : Scheme.{u}} (f : X ⟶ S) {a b : S} (h : a = b) :
    (fiberCongr f h).hom ≫ f.fiberι b = f.fiberι a := by
  cases h
  rfl

/-- The fibres of a morphism that is smooth of relative dimension `n` with geometrically integral
fibres have dimension `n`. -/
theorem topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}} (n : ℕ)
    (f : X ⟶ S) [SmoothOfRelativeDimension n f]
    (hGI : ∀ t : S, GeometricallyIntegral (f.fiberToSpecResidueField t)) (t : S) :
    topologicalKrullDim (f.fiber t) = (n : WithBot ℕ∞) := by
  have hloc (z : f.fiber t) : topologicalKrullDimAt (f.fiber t) z = (n : WithBot ℕ∞) := by
    obtain ⟨y, rfl⟩ := (f.fiberHomeo t).symm.surjective z
    obtain ⟨y, rfl⟩ := y
    exact fiberDimensionAt_eq_of_smoothOfRelativeDimension f n y
  have := hGI t
  have : IsIntegral (f.fiber t) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f.fiberToSpecResidueField t)
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt, iSup_congr hloc, iSup_const]

/-- A point of `X` lies in the support of `F` if and only if it lies in the support of `F` on its
fibre. -/
theorem mem_supp_fiber_iff_mem_supp {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsFiniteType] (x : X) :
    f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) ↔
      x ∈ SheafOfModules.supp F := by
  rw [DCAG.Modules.supp_pullback]
  simp only [Set.mem_preimage, Scheme.Hom.fiberι_asFiber]

/-- For a finite morphism `i`, the fibres of `i ≫ f` are integral over those of `f`. -/
private lemma isIntegralHom_fiberMapComp {T X S : Scheme.{u}} (i : T ⟶ X) [IsFinite i]
    (f : X ⟶ S) (s : S) : IsIntegralHom (Scheme.Hom.fiberMapComp i f s) := by
  have : IsFinite (pullback.snd i (f.fiberι s)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i (f.fiberι s)) ‹IsFinite i›
  have h : IsIntegralHom (pullback.snd i (f.fiberι s)) := inferInstance
  exact MorphismProperty.comp_mem _ (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) i).inv
    (pullback.snd i (f.fiberι s)) inferInstance h

/-- Let `i : Z ⟶ X` be a closed immersion with finite map `π : Z ⟶ Y` over `S`. Then the support on
the fibre over `s` of a direct image from `Z` has at most the dimension of the fibre of `Y`. -/
private lemma topologicalKrullDim_supp_fiber_le {X Y Z S : Scheme.{u}} {i : Z ⟶ X}
    [IsClosedImmersion i] {π : Z ⟶ Y} [IsFinite π] {b : X ⟶ S} {h : Y ⟶ S} (w : i ≫ b = π ≫ h)
    {G : Z.Modules} {F : X.Modules} [F.IsFiniteType]
    (e : (Scheme.Modules.pushforward i).obj G ≅ F) (s : S) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (b.fiberι s)).obj F)) ≤
      topologicalKrullDim (h.fiber s) := by
  let j := Scheme.Hom.fiberMapComp i b s
  have : IsClosedImmersion j := Scheme.Hom.fiberMapComp_isClosedImmersion i b s
  have hsub : SheafOfModules.supp ((Scheme.Modules.pullback (b.fiberι s)).obj F) ⊆ Set.range j := by
    rw [DCAG.Modules.supp_pullback, ← SheafOfModules.supp_eq_of_iso e]
    exact fun u hu ↦ (Scheme.Hom.range_fiberMapComp i b s).ge
      (DCAG.AlgebraicGeometry.FiniteSurjectiveCoherentSupport.supp_pushforward_subset i G
        i.isClosedEmbedding.isClosed_range subset_rfl hu)
  have hj : topologicalKrullDim (Set.range j) = topologicalKrullDim ((i ≫ b).fiber s) :=
    (IsHomeomorph.topologicalKrullDim_eq _ j.isEmbedding.toHomeomorph.isHomeomorph).symm
  have := isIntegralHom_fiberMapComp π h s
  refine ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans hj.le).trans
    ?_
  rw [w]
  exact topologicalKrullDim_le_of_isIntegralHom (Scheme.Hom.fiberMapComp π h s)

/-- In a commutative square with étale morphisms `u : U ⟶ X` and `v : V ⟶ S`, the support on the
fibre of the inverse image of `F` on `U` has at `p` the dimension of the support of `F` at `u p`. -/
private theorem topologicalKrullDimAt_supp_fiber_of_etale {X S U V : Scheme.{u}} {f : X ⟶ S}
    {u : U ⟶ X} [Etale u] {v : V ⟶ S} [Etale v] {b : U ⟶ V} (h : u ≫ f = b ≫ v) (F : X.Modules)
    [F.IsFiniteType] [((Scheme.Modules.pullback u).obj F).IsFiniteType] {p : U} {x : X}
    (hp : u p = x)
    (hx : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (hx' : b.asFiber p ∈ SheafOfModules.supp ((Scheme.Modules.pullback (b.fiberι (b p))).obj
      ((Scheme.Modules.pullback u).obj F))) :
    topologicalKrullDimAt (SheafOfModules.supp ((Scheme.Modules.pullback (b.fiberι (b p))).obj
        ((Scheme.Modules.pullback u).obj F))) ⟨b.asFiber p, hx'⟩ =
      topologicalKrullDimAt (SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ⟨f.asFiber x, hx⟩ := by
  subst hp
  have hs : v (b p) = f (u p) := (Scheme.apply_eq_of_comp_eq h p).symm
  let φ := fiberMap b u v f h (b p) ≫ (fiberCongr f hs).hom
  have := etale_fiberMap b u v f h (b p)
  have : Etale φ := inferInstanceAs (Etale (_ ≫ _))
  have hφ (y) : f.fiberι (f (u p)) (φ y) = u (b.fiberι (b p) y) := by
    refine Scheme.apply_eq_of_comp_eq ?_ y
    rw [Category.assoc, fiberCongr_hom_fiberι]
    exact pullback.lift_fst _ _ _
  have hpt : φ (b.asFiber p) = f.asFiber (u p) :=
    (f.fiberι (f (u p))).isEmbedding.injective (by
      rw [hφ, Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber])
  have hset : SheafOfModules.supp ((Scheme.Modules.pullback (b.fiberι (b p))).obj
      ((Scheme.Modules.pullback u).obj F)) =
      φ ⁻¹' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (u p)))).obj F) := by
    ext y
    simp only [DCAG.Modules.supp_pullback, Set.mem_preimage, hφ]
  have hφp : φ (b.asFiber p) ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (u p)))).obj F) := by rwa [hpt]
  exact (topologicalKrullDimAt_congr hset hx' hφp).trans
    ((topologicalKrullDimAt_preimage_eq_of_etale φ _ (SheafOfModules.isClosed_supp _)
      ⟨_, hφp⟩).trans
      (congrArg _ (Subtype.ext hpt)))

/-- Pure transcendence of a residue field extension does not depend on the name of the image point.
-/
private theorem purelyTranscendental_residueField_congr {V Y : Scheme.{u}} {h : Y ⟶ V} {y : Y}
    {v v' : V} (hv : h y = v) (hv' : h y = v')
    (H : letI := ((V.residueFieldCongr hv).inv ≫ h.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (V.residueField v) (Y.residueField y)) :
    letI := ((V.residueFieldCongr hv').inv ≫ h.residueFieldMap y).hom.toAlgebra
    PurelyTranscendental (V.residueField v') (Y.residueField y) := by
  subst hv
  subst hv'
  exact H

/-- For an elementary dévissage of `F` at `x` of relative dimension `n`, the support of the inverse
image of `F` on the fibre through the point of the étale neighbourhood of `x` has dimension `n`, and
has it at this point. -/
private theorem exists_dimension_of_elementaryDevissage {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} [F.IsFiniteType] {x : X} {hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}
    (D : ElementaryDevissage f F x hx)
    [((Scheme.Modules.pullback D.U.toBase).obj F).IsFiniteType]
    (hfib : ∀ t, topologicalKrullDim (D.h.fiber t) = D.n) :
    ∃ hmem : D.toBase.asFiber D.U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback
        (D.toBase.fiberι (D.toBase D.U.point))).obj ((Scheme.Modules.pullback D.U.toBase).obj F)),
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback
          (D.toBase.fiberι (D.toBase D.U.point))).obj
          ((Scheme.Modules.pullback D.U.toBase).obj F))) = D.n ∧
        topologicalKrullDimAt (SheafOfModules.supp ((Scheme.Modules.pullback
          (D.toBase.fiberι (D.toBase D.U.point))).obj
          ((Scheme.Modules.pullback D.U.toBase).obj F)))
          ⟨D.toBase.asFiber D.U.point, hmem⟩ = D.n := by
  have := D.closedImmersion
  have := D.finite_π
  have hmem := (mem_supp_fiber_iff_mem_supp D.toBase ((Scheme.Modules.pullback D.U.toBase).obj F)
    D.U.point).2 (by
      rw [DCAG.Modules.supp_pullback, Set.mem_preimage, D.U.map_point]
      exact (mem_supp_fiber_iff_mem_supp f F x).1 hx)
  have hat := (topologicalKrullDimAt_supp_fiber_of_etale D.commutes_base F D.U.map_point hx
    hmem).trans D.dimension
  refine ⟨hmem, le_antisymm
    ((topologicalKrullDim_supp_fiber_le D.commutes_closed D.sheafIso _).trans (hfib _).le) ?_, hat⟩
  rw [← hat, topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  exact le_iSup _ _

/-- An elementary dévissage of `F` at `x` defines a one-step dévissage of the inverse image of `F`
on the étale neighbourhood. -/
private theorem nonempty_oneStepDevissageAt_of_elementaryDevissage {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} [F.IsFiniteType] {x : X} {hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}
    (D : ElementaryDevissage f F x hx) (hpt : D.toBase D.U.point = D.V.point)
    [LocallyOfFiniteType D.toBase] [((Scheme.Modules.pullback D.U.toBase).obj F).IsQuasicoherent]
    [((Scheme.Modules.pullback D.U.toBase).obj F).IsFiniteType] :
    Nonempty (OneStepDevissageAt D.toBase ((Scheme.Modules.pullback D.U.toBase).obj F)
      D.U.point) := by
  have := D.smooth
  have : GeometricallyIntegral D.h :=
    (GeometricallyIntegral.iff_geometricallyIntegral_fiber D.h).2 D.integral_fibers
  have hfib := topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension D.n D.h D.integral_fibers
  obtain ⟨hmem, hdim, hat⟩ := exists_dimension_of_elementaryDevissage D hfib
  exact ⟨{
    toOneStepDevissage :=
      { Z := D.Z, Y := D.Y, i := D.i, π := D.π, g := D.h, G := D.G
        quasi_coherent_G := D.quasicoherent_G, finite_type_G := D.finiteType_G
        over_base := D.commutes_closed
        affine_X := D.affine_U, affine_S := D.affine_V, affine_Z := D.affine_Z
        affine_Y := D.affine_Y, closed_immersion := D.closedImmersion
        finite_presentation := D.finitePresentation, module_iso := D.sheafIso.symm
        finite := D.finite_π, smooth := D.smooth.smooth
        geometrically_irreducible := inferInstance
        fiber_dimension := fun t ↦ (hfib t).trans hdim.symm }
    mem_fiber_support := hmem
    dimension := hat.trans hdim.symm
    z := D.z
    y := D.π D.z
    i_z := D.point_closed
    π_z := rfl
    g_y := D.point_base.trans hpt.symm
    fiber_eq_singleton := Set.ext D.singleton_fiber
    residueField_purelyTranscendental :=
      purelyTranscendental_residueField_congr D.point_base _ D.pureTranscendental }⟩

/-- Let `F` be a quasi-coherent module of finite type on a scheme locally of finite type over `S`
and let `x` be a point of its support. Then the inverse image of `F` on an elementary étale
neighbourhood of `x` has a one-step dévissage over an elementary étale neighbourhood of `f x`. -/
@[stacks 05H6]
theorem exists_etaleNeighborhood_oneStepDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧
        (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          letI : LocallyOfFiniteType h := hft
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
          Nonempty (OneStepDevissageAt h
            ((Scheme.Modules.pullback U.toBase).obj F) U.point) := by
  obtain ⟨D⟩ := exists_elementaryDevissage f F x hx
  have hpt : D.toBase D.U.point = D.V.point := by
    rw [← D.point_closed, Scheme.apply_eq_of_comp_eq D.commutes_closed, D.point_base]
  have : LocallyOfFiniteType (D.toBase ≫ D.V.toBase) := D.commutes_base ▸ inferInstance
  have hft : LocallyOfFiniteType D.toBase := locallyOfFiniteType_of_comp D.toBase D.V.toBase
  have hq : ((Scheme.Modules.pullback D.U.toBase).obj F).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback D.U.toBase F ‹_›
  have hf : ((Scheme.Modules.pullback D.U.toBase).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType D.U.toBase.toLRSHom.toShHom F
  exact ⟨D.U, D.V, D.toBase, D.elementary_U, D.elementary_V, D.commutes_base, hpt, hft, hq, hf,
    nonempty_oneStepDevissageAt_of_elementaryDevissage D hpt⟩

end AlgebraicGeometry

end
