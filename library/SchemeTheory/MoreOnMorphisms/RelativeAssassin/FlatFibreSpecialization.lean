/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/FlatFibreSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.MorphismAssociatedPoints.BaseChange
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ValuationBaseChange
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ValuationClosedFibre
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative associated points at generic points of the fibres of a closure

Let `f : X ⟶ S` be locally of finite type and `F` a quasi-coherent `𝒪_X`-module of finite type.  Let
`y` be in the relative assassin of `F`, and `Y` the reduced closed subscheme on the closure of `y`.

## Main results

* `DCAG.RelativeAssassin.mem_relativeAssassin_of_isGenericPoint_fibre_closure`: a generic point of a
  fibre of `Y` is in the relative assassin of `F` if `F` is flat over `S` there.
* `DCAG.RelativeAssassin.exists_specializes_mem_associatedPoints_fibre`: if `F` is flat over `S`
  along the fibre over `s` and `y` specializes to a point of it, then `y` specializes to an
  associated point of `F` in this fibre.

## References

* [Stacks Project, Tag 0GSI](0GSI)
* [Stacks Project, Tag 05L3](05L3)
* [EGA IV, Proposition 12.1.1.5]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RelativeAssassin

/-- The inverse image of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
theorem isQuasicoherent_pullbackObj {X Z : Scheme.{u}} (p : Z ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] : ((Scheme.Modules.pullback p).obj F).IsQuasicoherent := by
  change ((modulePullback p.toLRSHom.toShHom).obj F).IsQuasicoherent
  have hF : F.IsQuasicoherent := inferInstance
  exact @SheafOfModules.modulePullback_isQuasicoherent _ _ p.toLRSHom.toShHom F hF

/-- A point of a quasi-sober space without other generalizations is a generic point of an
irreducible component. -/
theorem mem_genericPoints_of_forall_specializes {A : Type*} [TopologicalSpace A]
    [QuasiSober A] (a : A) (h : ∀ b : A, b ⤳ a → b = a) : a ∈ genericPoints A := by
  let Z : irreducibleComponents A :=
    ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩
  have hηa : (genericPoints.ofComponent Z : A) ⤳ a :=
    (genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent
  rw [← h _ hηa]
  exact (genericPoints.ofComponent Z).2

/-- Let `y` be a point of `X ×_S W` with images `x` and `w`, without other generalizations over `x`
and `w`.  Then `y` corresponds to a generic point of a component of `Spec (κ(x) ⊗ κ(w))`. -/
private theorem exists_isGenericPoint_specOfPoint {X S W : Scheme.{u}} {f : X ⟶ S} {g : W ⟶ S}
    (y : ↥(pullback f g)) (h : ∀ z, z ⤳ y → pullback.fst f g z = pullback.fst f g y →
      pullback.snd f g z = pullback.snd f g y → z = y) :
    ∃ C ∈ irreducibleComponents (Spec (Scheme.Pullback.Triplet.ofPoint y).tensor),
      IsGenericPoint (Scheme.Pullback.SpecOfPoint y) C := by
  let T := Scheme.Pullback.Triplet.ofPoint y
  let P : Spec T.tensor := Scheme.Pullback.SpecOfPoint y
  have hP : T.SpecTensorTo P = y := Scheme.Pullback.SpecTensorTo_SpecOfPoint y
  have hmin (r : Spec T.tensor) (hr : r ⤳ P) : r = P := by
    have hry : T.SpecTensorTo r = T.SpecTensorTo P :=
      (h _ (hP ▸ hr.map T.SpecTensorTo.continuous) (T.fst_SpecTensorTo_apply r)
        (T.snd_SpecTensorTo_apply r)).trans hP.symm
    exact eq_of_heq (Sigma.mk.inj_iff.mp
      ((Scheme.Pullback.carrierEquiv (f := f) (g := g)).symm.injective
        (a₁ := ⟨T, r⟩) (a₂ := ⟨T, P⟩) hry)).2
  exact ⟨closure {P}, mem_genericPoints_of_forall_specializes P hmin, isGenericPoint_closure⟩

/-- Let `Y` be a closed subscheme of `X`, and `η` a generic point of a component of the fibre over
`t` of the inverse image of `Y` in `X ×_S W`.  Then the image `y'` of `η` in `X ×_S W` corresponds
to a generic point of a component of the spectrum of the tensor product of the residue fields of the
images of `y'`. -/
theorem exists_isGenericPoint_specOfPoint_of_fibre_comap
    {X S W : Scheme.{u}} (f : X ⟶ S) (g : W ⟶ S) (Y : X.IdealSheafData) (t : W)
    (η : ((Y.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g).fiber t)
    (hη : closure ({η} : Set (((Y.comap (pullback.fst f g)).subschemeι ≫
        pullback.snd f g).fiber t)) ∈
      irreducibleComponents (((Y.comap (pullback.fst f g)).subschemeι ≫
        pullback.snd f g).fiber t))
    (hy : pullback.fst f g ((Y.comap (pullback.fst f g)).subschemeι
      (((Y.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g).fiberι t η)) ∈ Y.support) :
    ∃ C ∈ irreducibleComponents (Spec (Scheme.Pullback.Triplet.ofPoint
        ((Y.comap (pullback.fst f g)).subschemeι
          (((Y.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g).fiberι t η))).tensor),
      IsGenericPoint (Scheme.Pullback.SpecOfPoint ((Y.comap (pullback.fst f g)).subschemeι
        (((Y.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g).fiberι t η))) C := by
  let j := (Y.comap (pullback.fst f g)).subschemeι
  let q := pullback.snd f g
  refine exists_isGenericPoint_specOfPoint _ fun z hz hzx hzt ↦ ?_
  have hmem : z ∈ (Y.comap (pullback.fst f g)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change pullback.fst f g z ∈ Y.support
    rwa [hzx]
  obtain ⟨z, rfl⟩ : z ∈ Set.range j := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hmem
  obtain ⟨w, rfl⟩ : z ∈ Set.range ((j ≫ q).fiberι t) := ((j ≫ q).range_fiberι t).ge
    (hzt.trans (DCAG.ClosedFibreGenericPoint.apply_fiberι_comp q j t η))
  have hw : w ⤳ η := ((j ≫ q).fiberι t).isEmbedding.isInducing.specializes_iff.mp
    (j.isEmbedding.isInducing.specializes_iff.mp hz)
  exact congrArg (fun w ↦ j ((j ≫ q).fiberι t w)) (hw.antisymm (specializes_iff_closure_subset.2
    (hη.2 isIrreducible_singleton.closure hw.closure_subset))).eq

/-- Let `ξ` be a generic point of a component of the fibre of `Y` over `s`, with `F` flat over `S`
at its image `x`.  Then there are a valuation ring `A` and `g : Spec A ⟶ S` with the generic point
over `f y` and the closed point over `s`, such that the base change of `F` has a relative associated
point `y'` over `y`, and is flat over `A` at the image, over `x`, of a generic point of a component
of the closed fibre of the closure of `y'`. -/
theorem exists_valuation_base_change_associated_flat
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent]
    (y : X) (hy : y ∈ DCAG.Divisors.relativeAssassin f F)
    (Y : X.IdealSheafData)
    (hY : Y = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X)))
    (s : S) (x : X)
    (ξ : (Y.subschemeι ≫ f).fiber s)
    (hξ : closure ({ξ} : Set ((Y.subschemeι ≫ f).fiber s)) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber s))
    (hx : Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ) = x)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (g : Spec (.of A) ⟶ S),
      g (genericPoint (Spec (.of A))) = f y ∧
      g (closedPoint A) = s ∧
      (let X' := (pullback f g : Scheme.{u})
       let p : X' ⟶ X := pullback.fst f g
       let q : X' ⟶ Spec (.of A) := pullback.snd f g
       let Z : X'.IdealSheafData := Y.comap p
       let j : Z.subscheme ⟶ X' := Z.subschemeι
       ∃ η : (j ≫ q).fiber (genericPoint (Spec (.of A))),
         closure ({η} : Set ((j ≫ q).fiber (genericPoint (Spec (.of A))))) ∈
           irreducibleComponents ((j ≫ q).fiber (genericPoint (Spec (.of A)))) ∧
         p (j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)) = y ∧
         (let y' : X' := j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)
          let Y' : X'.IdealSheafData :=
            Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y'} : Set X'))
          IsIntegral Y'.subscheme ∧
          y' ∈ DCAG.Divisors.relativeAssassin q ((Scheme.Modules.pullback p).obj F) ∧
          ∃ ξ' : (Y'.subschemeι ≫ q).fiber (closedPoint A),
            closure ({ξ'} : Set ((Y'.subschemeι ≫ q).fiber (closedPoint A))) ∈
              irreducibleComponents ((Y'.subschemeι ≫ q).fiber (closedPoint A)) ∧
            p (Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι (closedPoint A) ξ')) = x ∧
            IsFlatOverAt q.toLRSHom.toShHom ((Scheme.Modules.pullback p).obj F)
              (Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι (closedPoint A) ξ')))) := by
  classical
  obtain ⟨A, hA, hDom, hVal, g, hg, hgs, η, hη, hpy, hInt, ξ', hξ', hpx⟩ :=
    DCAG.RelativeAssassin.exists_valuation_base_change_generic_component f y Y hY s x ξ hξ hx
  let : CommRing A := hA
  have : IsDomain A := hDom
  let : ValuationRing A := hVal
  let X' := pullback f g
  let p : X' ⟶ X := pullback.fst f g
  let q : X' ⟶ Spec (.of A) := pullback.snd f g
  let Z : X'.IdealSheafData := Y.comap p
  let j : Z.subscheme ⟶ X' := Z.subschemeι
  let y' : X' := j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)
  let Y' : X'.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y'} : Set X'))
  have hAssoc : y' ∈ DCAG.Divisors.relativeAssassin q
      ((Scheme.Modules.pullback p).obj F) := by
    rw [AlgebraicGeometry.mem_relativeAssassin_pullback_iff]
    refine ⟨?_, exists_isGenericPoint_specOfPoint_of_fibre_comap f g Y _ η hη ?_⟩
    · change p y' ∈ DCAG.Divisors.relativeAssassin f F
      rw [hpy]
      exact hy
    · change p y' ∈ Y.support
      rw [hpy, hY]
      exact DCAG.ClosedFibreGenericPoint.mem_support_vanishingIdeal_closure y
  have hflat'' := @AlgebraicGeometry.modulePullback_isFlatOverAt
    X S (Spec (.of A)) X' f g p q (IsPullback.of_hasPullback f g) F
    (inferInstance : F.IsQuasicoherent)
    (Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι (closedPoint A) ξ')) (by rw [hpx]; exact hflat)
  exact ⟨A, hA, hDom, hVal, g, hg, hgs, η, hη, hpy, hInt, hAssoc, ξ', hξ', hpx, hflat''⟩

/-- Let `y` be in the relative assassin of `F`, let `Y` be the reduced closed subscheme on the
closure of `y`, and let `ξ` be a generic point of a component of the fibre of `Y` over `s`.  If `F`
is flat over `S` at the image of `ξ` in `X`, then this image is in the relative assassin of `F`. -/
@[stacks 0GSI "the relative assassin conclusion",
  ega "IV 12.1.1.4" "z ∈ Ass(F_y)",
  ega "IV 12.1.1.5" "z ∈ Ass(F_y)"]
theorem mem_relativeAssassin_of_isGenericPoint_fibre_closure
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (y : X) (hy : y ∈ DCAG.Divisors.relativeAssassin f F)
    (Y : X.IdealSheafData)
    (hY : Y = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X)))
    (s : S) (ξ : (Y.subschemeι ≫ f).fiber s)
    (hξ : closure ({ξ} : Set ((Y.subschemeι ≫ f).fiber s)) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber s))
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F
      (Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ))) :
    Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ)
      ∈ DCAG.Divisors.relativeAssassin f F := by
  obtain ⟨A, hAcomm, hAdomain, hAvaluation, g, hgeneric, hclosed, hdata⟩ :=
    exists_valuation_base_change_associated_flat f F y hy Y hY s
      (Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ)) ξ hξ rfl hflat
  let : CommRing A := hAcomm
  have : IsDomain A := hAdomain
  let : ValuationRing A := hAvaluation
  obtain ⟨η, hηcomp, hpy, hrest⟩ := hdata
  let X' := pullback f g
  let p : X' ⟶ X := pullback.fst f g
  let q : X' ⟶ Spec (.of A) := pullback.snd f g
  let Z : X'.IdealSheafData := Y.comap p
  let j : Z.subscheme ⟶ X' := Z.subschemeι
  let y' : X' := j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)
  let Y' : X'.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y'} : Set X'))
  obtain ⟨hY'integral, hy', ξ', hξ'comp, hpx, hflat'⟩ := hrest
  let x' : X' := Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι (closedPoint A) ξ')
  have hy'generic : q y' = genericPoint (Spec (.of A)) :=
    DCAG.ClosedFibreGenericPoint.apply_fiberι_comp q j (genericPoint (Spec (.of A))) η
  let : ((Scheme.Modules.pullback p).obj F).IsQuasicoherent := isQuasicoherent_pullbackObj p F
  have hx' : x' ∈ DCAG.Divisors.relativeAssassin q ((Scheme.Modules.pullback p).obj F) :=
    mem_relativeAssassin_of_isGenericPoint_closedFibre q ((Scheme.Modules.pullback p).obj F)
      y' hy' hy'generic Y' rfl ξ' hξ'comp hflat'
  have hbase := (AlgebraicGeometry.mem_relativeAssassin_pullback_iff f g F x').mp hx'
  rw [hpx] at hbase
  exact hbase.1

/-- Let `F` be flat over `S` at the points of the fibre over `s`.  Then a point of the relative
assassin of `F` that specializes to a point of this fibre specializes to an associated point of `F`
in this fibre. -/
@[stacks 05L3]
theorem exists_specializes_mem_associatedPoints_fibre
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (s : S)
    (hflat : ∀ t : f.fiber s, IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s t))
    {x' : X} (hx' : x' ∈ DCAG.Divisors.relativeAssassin f F)
    (hmeets : ∃ t : f.fiber s, x' ⤳ f.fiberι s t) :
    ∃ x : f.fiber s, x' ⤳ f.fiberι s x ∧
      x ∈ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  obtain ⟨t, ht⟩ := hmeets
  let Y : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x'} : Set X))
  have hrange : Set.range Y.subschemeι = closure ({x'} : Set X) :=
    Y.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  obtain ⟨y, hy⟩ : f.fiberι s t ∈ Set.range Y.subschemeι := hrange.ge ht.mem_closure
  have hgy : (Y.subschemeι ≫ f) y = s := (congrArg f hy).trans (f.apply_fiberι s t)
  have hC := irreducibleComponent_mem_irreducibleComponents
    (((Y.subschemeι ≫ f).fiberHomeo s).symm ⟨y, hgy⟩)
  have hcomp : closure ({hC.1.genericPoint} : Set ((Y.subschemeι ≫ f).fiber s)) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber s) := by
    rwa [hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)]
  have hfs : f (Y.subschemeι ((Y.subschemeι ≫ f).fiberι s hC.1.genericPoint)) = s :=
    DCAG.ClosedFibreGenericPoint.apply_fiberι_comp f Y.subschemeι s _
  obtain ⟨x, hx⟩ : Y.subschemeι ((Y.subschemeι ≫ f).fiberι s hC.1.genericPoint) ∈
      Set.range (f.fiberι s) := (f.range_fiberι s).ge hfs
  have hηrel : Y.subschemeι ((Y.subschemeι ≫ f).fiberι s hC.1.genericPoint)
      ∈ DCAG.Divisors.relativeAssassin f F :=
    mem_relativeAssassin_of_isGenericPoint_fibre_closure f F x' hx' Y rfl s
      hC.1.genericPoint hcomp (by rw [← hx]; exact hflat x)
  refine ⟨x, specializes_iff_mem_closure.mpr ?_, ?_⟩
  · rw [hx, ← hrange]
    exact Set.mem_range_self _
  · exact (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin f F s x).mpr
      (by rw [hx]; exact hηrel)

end DCAG.RelativeAssassin
