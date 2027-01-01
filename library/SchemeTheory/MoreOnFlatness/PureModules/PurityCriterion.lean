/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/PurityCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.PurityDescent
public import SchemeTheory.MoreOnFlatness.PureModules.EtaleBaseChange
public import SchemeTheory.MoreOnFlatness.RelativelyPure.QuasiFinitePointedBaseChange
public import SchemeTheory.MoreOnMorphisms.Henselization
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FlatFibreSpecialization
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite

/-!
# An étale criterion for purity along a fibre

Let `ℱ` be a quasi-coherent module of finite type on a scheme `X` of finite type over `S`,
flat over `S` at the points of the fibre over `s`.  Let `(S', s')` be an elementary étale
neighbourhood of `(S, s)`, `X' ⟶ X` étale and `X' ⟶ S'` a compatible morphism of finite type, such
that the inverse image of `ℱ` on `X'` is pure along the fibre over `s'` and the image of `X'` in
`X ×_S S'` contains the associated points of the fibre over `s'`.  Then `ℱ` is pure along the fibre
over `s` if and only if the image contains the points of the relative assassin of the base change of
`ℱ` over the generalizations of `s'`.

## Main results

* `AlgebraicGeometry.isPureAlong_iff_relativeAssassin_specializing_mem_range`: the criterion.
* `AlgebraicGeometry.exists_specializes_fiberι_of_isPureAlong`: if `ℱ` is pure along the fibre over
  `s`, then every point of the relative assassin over a generalization of `s` specializes to a point
  of the fibre.
* `AlgebraicGeometry.isPureAlong_of_etale`: purity descends along étale morphisms to `X` whose image
  contains the relative assassin over the generalizations of `s`.
* `AlgebraicGeometry.baseChangeFiber_fst_injective`: if `s'` and its image `s` have the same residue
  field, then the fibre of `X ×_S S'` over `s'` injects into `X`.

## References

* [Stacks Project, Tag 05L4](https://stacks.math.columbia.edu/tag/05L4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If the module is pure along the fibre over `s`, then every point of its relative assassin over a
generalization of `s` specializes to a point of the fibre. -/
theorem exists_specializes_fiberι_of_isPureAlong (P : PrePureSituation.{u})
    (hP : IsPureAlong P) {x : P.X} (hx : x ∈ DCAG.Divisors.relativeAssassin P.f P.F)
    (hbase : P.f.base x ⤳ P.s) :
    ∃ y : P.f.fiber P.s, x ⤳ P.f.fiberι P.s y := by
  by_contra hspec
  refine hP
    { T := P.S
      g := 𝟙 P.S
      t' := P.f.base x
      t := P.s
      specializes := hbase
      mapsToChosenPoint := by simp
      X_T := P.X
      toX := 𝟙 P.X
      toT := P.f
      isPullback := IsPullback.id_horiz P.f
      xi := x
      xi_liesOver := rfl } inferInstance
    (EtaleNeighborhood.isElementary_self P.S P.s) ⟨?_, ?_⟩
  · change x ∈ DCAG.Divisors.relativeAssassin P.f ((Scheme.Modules.pullback (𝟙 P.X)).obj P.F)
    rw [relativeAssassin_eq_of_moduleIso P.f ((Scheme.Modules.pullbackId P.X).app P.F)]
    exact hx
  · refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨y, rfl⟩ := hz.2
    exact hspec ⟨y, specializes_iff_mem_closure.mpr hz.1⟩

/-- Let `i : X' ⟶ X` be étale and suppose that its image contains the points of the relative
assassin of `F` over the generalizations of `s`.  If the inverse image of `F` on `X'` is pure along
the fibre over `s`, then so is `F`. -/
theorem isPureAlong_of_etale {P : PrePureSituation.{u}} {X' : Scheme.{u}} (i : X' ⟶ P.X)
    [Etale i] (p : X' ⟶ P.S) [LocallyOfFiniteType p] [QuasiCompact p] (h : i ≫ P.f = p)
    (G : X'.Modules) [G.IsFiniteType] [G.IsQuasicoherent]
    (e : G ≅ (Scheme.Modules.pullback i).obj P.F)
    (hG : IsPureAlong ({ S := P.S, X := X', f := p, F := G, s := P.s } : PrePureSituation.{u}))
    (hi : ∀ x ∈ DCAG.Divisors.relativeAssassin P.f P.F, P.f x ⤳ P.s → x ∈ Set.range i) :
    IsPureAlong P := by
  subst h
  rw [isPureAlong_iff] at hG ⊢
  intro D hD hD' hImp
  have hx : P.f (D.toX D.xi) = D.g D.t' := by
    rw [← Scheme.Hom.comp_apply, D.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg D.g D.xi_liesOver
  obtain ⟨y, hy⟩ := hi (D.toX D.xi)
    (map_mem_relativeAssassin_of_isPullback D.isPullback P.F hImp.1)
    (hx ▸ D.mapsToChosenPoint ▸ D.specializes.map D.g.continuous)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := D.toX) y D.xi hy
  have : LocallyOfFiniteType D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  let D' : ImpurityDiagram { S := P.S, X := X', f := i ≫ P.f, F := G, s := P.s } :=
    { T := D.T, g := D.g, t' := D.t', t := D.t, specializes := D.specializes
      mapsToChosenPoint := D.mapsToChosenPoint
      X_T := pullback i D.toX
      toX := pullback.fst i D.toX
      toT := pullback.snd i D.toX ≫ D.toT
      isPullback := (IsPullback.of_hasPullback i D.toX).paste_vert D.isPullback
      xi := w
      xi_liesOver := (congrArg D.toT hw).trans D.xi_liesOver }
  let e' : D'.pulledBack _ ≅
      (Scheme.Modules.pullback (pullback.snd i D.toX)).obj (D.pulledBack P) :=
    (Scheme.Modules.pullback (pullback.fst i D.toX)).mapIso e ≪≫
      (Scheme.Modules.pullbackComp _ i).app P.F ≪≫
        (Scheme.Modules.pullbackCongr pullback.condition).app P.F ≪≫
          ((Scheme.Modules.pullbackComp _ D.toX).app P.F).symm
  refine hG D' hD hD' ⟨?_, closure_inter_range_fiberι_eq_empty (g := 𝟙 D.T)
    (Category.comp_id _).symm (hw ▸ hImp.2)⟩
  rw [relativeAssassin_eq_of_moduleIso _ e', mem_relativeAssassin_comp_iff_of_etale, hw]
  exact hImp.1

/-- A point of the fibre of `X ×_Y Y'` over `z` maps to `g z` in `Y`. -/
private theorem apply_fst_fiberι_pullback {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (z : Y')
    (w : (pullback.snd f g).fiber z) :
    f (pullback.fst f g ((pullback.snd f g).fiberι z w)) = g z := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
    (pullback.snd f g).apply_fiberι]

/-- If the residue field of `z` is that of its image in `Y`, then the fibre of `X ×_Y Y'` over `z`
injects into `X`. -/
theorem baseChangeFiber_fst_injective {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (z : Y')
    [IsIso (g.residueFieldMap z)] :
    Function.Injective fun w : (pullback.snd f g).fiber z =>
      pullback.fst f g ((pullback.snd f g).fiberι z w) := by
  have hiso : IsIso (baseChangeFiberMap f g z) := isIso_baseChangeFiberMap f g z
  have key : ∀ w : (pullback.snd f g).fiber z,
      f.fiberι (g z) (baseChangeFiberMap f g z w) =
        pullback.fst f g ((pullback.snd f g).fiberι z w) := by
    intro w
    have h := congrArg (fun m : (pullback.snd f g).fiber z ⟶ X => m w)
      (baseChangeFiberMap_comp_fiberι f g z)
    simpa [Scheme.Hom.comp_apply] using h
  intro w₁ w₂ h
  have h2 : f.fiberι (g z) (baseChangeFiberMap f g z w₁)
      = f.fiberι (g z) (baseChangeFiberMap f g z w₂) := by
    rwa [key, key]
  exact (baseChangeFiberMap f g z).homeomorph.injective
    ((f.fiberι (g z)).isEmbedding.injective h2)

/-- Let `(S', s')` be an elementary étale neighbourhood of `(S, s)`, `z` a point of the fibre of
`X ×_S S'` over `s'` and `y` a point of `X'` over `s'` with the same image as `z` in `X`.  Then
`X' ⟶ X ×_S S'` maps `y` to `z`. -/
theorem pullbackLift_eq_fiberι_of_fst_eq {X S X' : Scheme.{u}} (f : X ⟶ S) {s : S}
    (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (p : X' ⟶ U.scheme) (g : X' ⟶ X) (hcomm : g ≫ f = p ≫ U.toBase)
    (z : (pullback.snd f U.toBase).fiber U.point) (y : X') (hpy : p y = U.point)
    (hgy : g y = pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point z)) :
    pullback.lift g p hcomm y = (pullback.snd f U.toBase).fiberι U.point z := by
  have : IsIso (U.toBase.residueFieldMap U.point) :=
    (EtaleNeighborhood.isElementary_iff U).mp hU
  have hmem : pullback.lift g p hcomm y ∈ (pullback.snd f U.toBase) ⁻¹' {U.point} := by
    change (pullback.snd f U.toBase) (pullback.lift g p hcomm y) = U.point
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd, hpy]
  obtain ⟨z', hz'⟩ := ((pullback.snd f U.toBase).range_fiberι U.point).ge hmem
  have hzz : z' = z := by
    refine baseChangeFiber_fst_injective f U.toBase U.point ?_
    change pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point z')
      = pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point z)
    rw [hz', ← Scheme.Hom.comp_apply, pullback.lift_fst, hgy]
  rw [← hz', hzz]

/-- If `F` is flat over `S` at the image of a point `y` of `X ×_S S'`, then its base change is flat
over `S'` at `y`. -/
private theorem isFlatOverAt_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (F : X.Modules) [hF : F.IsQuasicoherent] (y : ↑(pullback f g))
    (h : IsFlatOverAt f.toLRSHom.toShHom F (pullback.fst f g y)) :
    IsFlatOverAt (pullback.snd f g).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst f g)).obj F) y := by
  let F₀ : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) := F
  have : F₀.IsQuasicoherent := hF
  exact isFlatOverAt_of_moduleIso (pullback.snd f g).toLRSHom.toShHom
    (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (pullback.fst f g).toLRSHom.toShHom).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst f g))).app F) y
    (modulePullback_isFlatOverAt (IsPullback.of_hasPullback f g) F₀ y h)

/-- If the module is pure along the fibre over `s` and flat over `S` at the points of the fibre,
then every point of its relative assassin over a generalization of `s` specializes to an associated
point of the fibre over `s`. -/
private theorem exists_specializes_mem_associatedPoints_of_isPureAlong {P : PrePureSituation.{u}}
    (hP : IsPureAlong P)
    (hflat : ∀ z : P.f.fiber P.s, IsFlatOverAt P.f.toLRSHom.toShHom P.F (P.f.fiberι P.s z))
    {x : P.X} (hx : x ∈ DCAG.Divisors.relativeAssassin P.f P.F) (hs : P.f x ⤳ P.s) :
    ∃ z : P.f.fiber P.s, x ⤳ P.f.fiberι P.s z ∧ z ∈ DCAG.Divisors.associatedPoints
      ((Scheme.Modules.pullback (P.f.fiberι P.s)).obj P.F) :=
  DCAG.RelativeAssassin.exists_specializes_mem_associatedPoints_fibre P.f P.F P.s hflat hx
    (exists_specializes_fiberι_of_isPureAlong P hP hx hs)

/-- Let `ℱ` be flat over `S` at the points of the fibre over `s` and `(S', s')` an étale
neighbourhood of `(S, s)`.  Let `X' ⟶ X` be étale and `X' ⟶ S'` a compatible morphism of finite
type, such that the inverse image of `ℱ` on `X'` is pure along the fibre over `s'` and the image of
`X'` in `X ×_S S'` contains the associated points of the base change of `ℱ` in the fibre over `s'`.
Then `ℱ` is pure along the fibre over `s` if and only if the image contains every point of the
relative assassin of the base change over a generalization of `s'`. -/
@[stacks 05L4]
theorem isPureAlong_iff_relativeAssassin_specializing_mem_range
    {X S X' : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (s : S) (U : EtaleNeighborhood S s)
    (p : X' ⟶ U.scheme) [LocallyOfFiniteType p] [QuasiCompact p]
    (g : X' ⟶ X) [Etale g] (hcomm : g ≫ f = p ≫ U.toBase)
    (hflat : ∀ x : f.fiber s, IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x))
    (hpure' : IsPureAlong
      ({ S := U.scheme
         X := X'
         f := p
         F := (Scheme.Modules.pullback g).obj F
         isFiniteType := SheafOfModules.pullback_isFiniteType g.toLRSHom.toShHom F
         s := U.point } : PrePureSituation.{u}))
    (hcover : ∀ z : (pullback.snd f U.toBase).fiber U.point,
      z ∈ DCAG.Divisors.associatedPoints
          ((Scheme.Modules.pullback ((pullback.snd f U.toBase).fiberι U.point)).obj
            ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F)) →
        ∃ y : X', pullback.lift g p hcomm y =
          (pullback.snd f U.toBase).fiberι U.point z) :
    IsPureAlong ({ S := S, X := X, f := f, F := F, s := s } : PrePureSituation.{u}) ↔
      ∀ x : pullback (C := Scheme.{u}) f U.toBase,
        x ∈ DCAG.Divisors.relativeAssassin (pullback.snd f U.toBase)
            ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F) →
          pullback.snd f U.toBase x ⤳ U.point →
            x ∈ Set.range (pullback.lift g p hcomm) := by
  let P : PrePureSituation.{u} := { S := S, X := X, f := f, F := F, s := s }
  have hfst : pullback.lift g p hcomm ≫ pullback.fst f U.toBase = g := pullback.lift_fst _ _ _
  have := etale_pullback_lift_of_etale f U.toBase g p hcomm
  constructor
  · intro hP x hx hs
    have hqf : quasiFiniteAt U.toBase U.point := by
      obtain ⟨_, _⟩ := locallyQuasiFinite_of_etale U.toBase
      exact (forall_quasiFiniteAt_iff U.toBase).2 ⟨inferInstance, inferInstance⟩ U.point
    have hQ : IsPureAlong (P.baseChange U.toBase U.point) :=
      isPureAlong_of_quasiFiniteAt_of_isPureAlong (P := P) U.toBase U.map_point
        (pullback.fst f U.toBase) (IsPullback.of_hasPullback f U.toBase) (Iso.refl _) hqf hP
    obtain ⟨z, hxz, hz⟩ := exists_specializes_mem_associatedPoints_of_isPureAlong hQ (fun z ↦ by
      have h : f _ = s := (apply_fst_fiberι_pullback f U.toBase U.point z).trans U.map_point
      have := hflat ((f.fiberHomeo s).symm ⟨_, h⟩)
      rw [f.fiberι_fiberHomeo_symm] at this
      exact isFlatOverAt_pullback_snd f U.toBase F _ this) hx hs
    exact hxz.mem_open (pullback.lift g p hcomm).isOpenMap.isOpen_range (hcover z hz)
  · exact fun h ↦ isPureAlong_of_isPureAlong_baseChange (P := P) U.toBase U.map_point
      (Flat.stalkMap U.toBase U.point) (isPureAlong_of_etale (P := P.baseChange U.toBase U.point)
        (pullback.lift g p hcomm) p (pullback.lift_snd _ _ _) _
        ((Scheme.Modules.pullbackCongr hfst.symm).app F ≪≫
          ((Scheme.Modules.pullbackComp _ (pullback.fst f U.toBase)).app F).symm) hpure' h)

end AlgebraicGeometry
