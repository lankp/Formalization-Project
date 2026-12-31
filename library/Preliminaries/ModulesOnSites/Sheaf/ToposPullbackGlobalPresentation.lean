/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackGlobalPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFinitePresentation
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCoarsening

/-!
# Global presentations, slices and pullbacks

## Main results

* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_hasGlobalPresentation`: a sheaf of modules with a
  global presentation is quasi-coherent.
* `DCAG.Sheaves.Quasicoherence.isQuasicoherentOnSite_pullbackModules_of_presentation`: the pullback
  along a morphism of ringed topoi of a sheaf of modules with a presentation is quasi-coherent.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DF](https://stacks.math.columbia.edu/tag/03DF)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

/-! ### A global presentation passes to a slice site -/

section Over

universe u v w s t

/-- Restriction to a slice commutes with the lift to a larger universe. -/
private noncomputable def overUliftIso {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}} (U : C)
    (N : _root_.SheafOfModules.{s} R) :
    (_root_.SheafOfModules.overFunctor.{max t s} R U).obj
        (_root_.SheafOfModules.uliftForPresentation.{u, v, w, s, t} N) ≅
      _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, s, t}
        ((_root_.SheafOfModules.overFunctor.{s} R U).obj N) :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      ext x
      rfl))

/-- A colimit-preserving functor carries a coproduct cofan to a coproduct cofan, after precomposing
the inclusions with an isomorphism onto the image of the summand. -/
private noncomputable def isColimitCofanMapPrecompose {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {I : Type*} [PreservesColimitsOfShape (Discrete I) F] {A P : C} {B : D}
    (e : B ≅ F.obj A) (ι : I → (A ⟶ P)) (h : IsColimit (Cofan.mk P ι)) :
    IsColimit (Cofan.mk (F.obj P) (fun i => e.hom ≫ F.map (ι i))) :=
  isColimitCofanMkOfIso e _
    ((Cofan.isColimitMapCoconeEquiv F _ (Cofan.mk P ι)).toFun (isColimitOfPreserves F h))

/-- The covering of an object by itself, indexed by a single member, is covering. -/
private theorem ofArrows_id_mem {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C) :
    Sieve.ofArrows (fun _ : ULift.{max u v} PUnit => U) (fun _ => 𝟙 U) ∈ J U :=
  J.superset_covering (fun _ g _ => (Sieve.mem_ofArrows_iff ..).mpr
    ⟨ULift.up PUnit.unit, g, by simp⟩) (J.top_mem U)

/-- The restriction to a slice of a sheaf of modules with a global presentation has a global
presentation. -/
theorem hasGlobalPresentation_over {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M : _root_.SheafOfModules.{t} R) (U : C)
    (h : M.HasGlobalPresentation) : (M.over U).HasGlobalPresentation := by
  classical
  let F := _root_.SheafOfModules.overFunctor.{max u v w t} R U
  let _ : PreservesColimitsOfSize.{max u v w t, max u v w t} F :=
    overFunctor_preservesColimits.{u, v, w, t} R U
  let _ : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let _ : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink F
  let η₁ : F.obj (_root_.SheafOfModules.uliftForPresentation.{u, v, w, w, max u v t}
      (_root_.SheafOfModules.unit R)) ≅
      _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v t}
        (_root_.SheafOfModules.unit (R.over U)) :=
    overUliftIso.{u, v, w, w, max u v t} U (_root_.SheafOfModules.unit R)
  let ηM : F.obj (_root_.SheafOfModules.uliftForPresentation.{u, v, w, t, max u v w} M) ≅
      _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, t, max u v w} (M.over U) :=
    overUliftIso.{u, v, w, t, max u v w} U M
  obtain ⟨I, K, P, Q, ι, κ, hP, hQ, a, b, hab, hc⟩ := h
  let ι' : ∀ _ : I, _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v t}
      (_root_.SheafOfModules.unit (R.over U)) ⟶ F.obj P := fun i => η₁.inv ≫ F.map (ι i)
  let κ' : ∀ _ : K, _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v t}
      (_root_.SheafOfModules.unit (R.over U)) ⟶ F.obj Q := fun i => η₁.inv ≫ F.map (κ i)
  have hP' : Nonempty (IsColimit (Cofan.mk (F.obj P) ι')) :=
    ⟨isColimitCofanMapPrecompose F η₁.symm ι hP.some⟩
  have hQ' : Nonempty (IsColimit (Cofan.mk (F.obj Q) κ')) :=
    ⟨isColimitCofanMapPrecompose F η₁.symm κ hQ.some⟩
  let b' : F.obj P ⟶ _root_.SheafOfModules.uliftForPresentation.{max u v, v, w, t, max u v w}
      (M.over U) := F.map b ≫ ηM.hom
  have hab' : F.map a ≫ b' = 0 := by
    simp only [b', ← Category.assoc, ← F.map_comp, hab, F.map_zero, zero_comp]
  exact ⟨I, K, F.obj P, F.obj Q, ι', κ', hP', hQ', F.map a, b', hab',
    ⟨(isColimitCoforkMapOfIsColimit' F hab hc.some).ofIsoColimit (Cofork.ext ηM (by simp [b']))⟩⟩

end Over

/-! ### Quasi-coherence on the site from a global presentation -/

section Quasicoherent

universe u v r m ww

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A sheaf of modules with a global presentation is quasi-coherent on the site. -/
theorem isQuasicoherentOnSite_of_hasGlobalPresentation (M : _root_.SheafOfModules.{m} R)
    (h : M.HasGlobalPresentation.{u, v, r, m}) : M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U :=
    ⟨ULift.{max u v} PUnit, fun _ => U, fun _ => 𝟙 U,
      ofArrows_id_mem J U,
      fun _ => hasGlobalPresentation_over M U h⟩

variable [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A sheaf of modules with a `SheafOfModules.Presentation` is quasi-coherent on the site. -/
theorem isQuasicoherentOnSite_of_presentation {M : _root_.SheafOfModules.{r} R}
    (P : M.Presentation) : M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_hasGlobalPresentation M
    (hasGlobalPresentation_of_presentation P)

omit [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}] in
/-- A sheaf of modules with quasi-coherent data in Mathlib's sense is quasi-coherent on the site. -/
theorem isQuasicoherentOnSite_of_quasicoherentData {M : _root_.SheafOfModules.{r} R}
    [∀ W : C, HasWeakSheafify (J.over W) AddCommGrpCat.{r}]
    [∀ W : C, (J.over W).WEqualsLocallyBijective AddCommGrpCat.{r}]
    (q : M.QuasicoherentData.{ww}) : M.IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation M).2
    ⟨q.shrink.I, q.shrink.X, q.shrink.coversTop,
      fun i => hasGlobalPresentation_of_presentation (q.shrink.presentation i)⟩

end Quasicoherent

end DCAG.SheafOfModules

namespace DCAG.Sheaves.Quasicoherence

/-! ### Pullback along a morphism of ringed topoi: the globally presented case -/

section Global

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.FinitePresentation

universe v u v' u' w

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The inverse image of sheaves of modules along a morphism of topoi preserves colimits. -/
@[sga "4 IV 13.6" "special case"]
instance preservesColimitsOfSize_inverseImageModules :
    PreservesColimitsOfSize.{w, w}
      (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (inverseImageAdjDirectImageModules f.toToposHom
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).leftAdjoint_preservesColimits

/-- The pullback along a morphism of ringed topoi of a sheaf of modules with a presentation is
quasi-coherent. -/
theorem isQuasicoherentOnSite_pullbackModules_of_presentation
    {F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (P : F.Presentation) :
    ((f.pullbackModules).obj F).IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_presentation
    (presentationPullbackModules f P)

end Global

end DCAG.Sheaves.Quasicoherence

end
