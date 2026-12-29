/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackGlobalPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFinitePresentation
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global presentations, restriction to a slice site, and pullback along a morphism of ringed topoi

A sheaf of modules on a ringed site *has a global presentation* when it is the cokernel of a
morphism between two coproducts of copies of the structure sheaf; Stacks 03DL (6) calls it
*quasi-coherent* when it has a global presentation on the members of a covering of each object of
the site.  Mathlib spells one such cokernel diagram as a `SheafOfModules.Presentation` — a family
of global sections generating the module together with a family generating the kernel of the
resulting morphism out of the free module — while `SheafOfModules.HasGlobalPresentation` spells it
by universal properties, after a universe lift which bounds the two index types.

This file proves that a global presentation passes to a slice site, and draws from that the
quasi-coherent clause of Stacks 03DO for a module that has a global presentation outright.  The
one step of that clause which does **not** follow is isolated as a hypothesis:
`DCAG.Sheaves.Quasicoherence.isQuasicoherentOnSite_pullbackModules_of_mapData` says that
supplying the localization of the morphism of ringed topoi finishes it.

## Main results

* `DCAG.SheafOfModules.hasGlobalPresentation_over`: **a global presentation passes to a slice
  site**, with no hypothesis on the site and with the universes of the site independent of the
  universe of the module sections.
* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_hasGlobalPresentation` and
  `DCAG.SheafOfModules.isQuasicoherentOnSite_of_presentation`: a sheaf of modules with a global
  presentation is quasi-coherent on the site.
* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_quasicoherentData` and
  `DCAG.SheafOfModules.nonempty_quasicoherentData_of_isQuasicoherentOnSite`: Mathlib's
  `SheafOfModules.QuasicoherentData` and `SheafOfModules.IsQuasicoherentOnSite` agree, the second
  implication on a site whose slices are essentially small in the universe of the sections.
* `DCAG.Sheaves.Quasicoherence.isQuasicoherentOnSite_pullbackModules_of_presentation`:
  **the quasi-coherent clause of Stacks 03DO for a module with a global presentation.** The
  pullback `f^*F = O_C ⊗_{f⁻¹O_D} f⁻¹F` of Stacks 03D6 (2) of a sheaf of `O_D`-modules admitting
  a `SheafOfModules.Presentation` is quasi-coherent.

## Implementation notes

**Why the slice statement is made for `HasGlobalPresentation` and not for `Presentation`.**
Transporting a `SheafOfModules.Presentation` along a functor asks that functor to preserve
colimits, and restriction to a slice site is `SheafOfModules.pushforward` along
`CategoryTheory.Over.forget`, which Mathlib makes a left adjoint only when the underlying functor
of sites is one — for `Over.forget` that needs binary products in the site.  The route that needs
no hypothesis on the site passes instead through the pushforward of *abelian* sheaves along
`Over.forget`, a left adjoint because `Over.forget` is cocontinuous; but its right adjoint is a
Kan extension, so that adjunction exists only at a universe of sections containing the universes
of the site.  `SheafOfModules.HasGlobalPresentation` is stated after exactly such a universe
lift, which is why `DCAG.SheafOfModules.hasGlobalPresentation_over` holds with the universes of
the site and of the module sections independent, while
`DCAG.SheafOfModules.presentationOver` — which has to come back down — needs the slice to be
essentially small in the universe of the sections, through
`DCAG.SheafOfModules.nonempty_presentation_of_hasGlobalPresentation`.

**What the quasi-coherent clause of Stacks 03DO needs, and where it is supplied.** The
statements below transport one
global presentation along one functor, and that is all pullback can do unaided: the presentations
of a quasi-coherent `F` live on a covering of the *target* site, while quasi-coherence of `f^*F`
asks for presentations on a covering of the *source* site, and a morphism of topoi carries no
objects of one site to objects of the other.  Carrying a presentation across requires, for a
member `V` of a covering of an object of the source site, a colimit-preserving functor from
modules on the slice at some member `W` of the given covering of the target site to modules on
the slice at `V`, agreeing with `f^*` at `F`; that is the content of
`DCAG.SheafOfModules.QuasicoherentData.MapData`, and the functor it asks for is the pullback
along the localized morphism of ringed topoi, i.e. the content of Section 03DG of the source.
Nothing here constructs it, and `isQuasicoherentOnSite_pullbackModules_of_mapData` is the precise
statement that it is the only thing the clause is missing.  That datum is now built, for the
case Section 03DG reduces to — a morphism of ringed *sites* presented by a left exact continuous
functor — as `DCAG.Sheaves.LocalizedPullback.localizedPullbackMapData` in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalizedPullbackQuasicoherent.lean`, out of the
pullback along the localized morphism of ringed topoi of Stacks 04J0; the reduction of an
arbitrary morphism of ringed topoi to that case is the square of Stacks 03CR, carried out in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalTypesToposPullback.lean`.  So the clause is
proved, and the hypothesis of the statements below is no longer open — it is simply not
discharged *here*.  Section 03DG is in addition carried out for the
special case of a comparison presented by a special cocontinuous functor of sites, in
`Preliminaries.SitesAndSheaves.Topos.LocalizedSpecialCocontinuous`, whose
`DCAG.LocalizedDenseSubsite.sliceEquivalence` is the localized functor for that case.  The
sibling clause 03DL (7) escapes
this because a *finite* presentation is recorded by the sections of a sheaf of sets indexed by
`ℕ × ℕ`, which does transport along `f⁻¹`; see the implementation notes of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackQuasicoherence.lean`.

**No tag attribute is carried here.** Every statement below about pullback either assumes a
global presentation of `F` or assumes the localization data, so none of them states a clause of
Stacks 03DO.  The clause 03DO (6) itself is
`AlgebraicGeometry.RingedToposHom.isQuasicoherentOnSite_pullbackModules`, which carries its
attribute alongside the clauses (1), (2) and (3) in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalTypesToposPullback.lean`; the remaining three
clauses carry theirs at
`DCAG.Sheaves.LocalGeneration.pullbackModules_isLocallyGeneratedByOnSite` (4),
`DCAG.Sheaves.FiniteType.pullbackModules_isFiniteType` (5) and
`DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules` (7).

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

/-- Restriction to a slice site commutes with the universe lift of the module sections: both are
the identity on sections. -/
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

/-- Precomposing the inclusions of a coproduct with an isomorphism of the summand leaves a
coproduct. -/
private noncomputable def isColimitCofanPrecomposeIso {D : Type*} [Category D] {I : Type*}
    {A B Z : D} (e : A ≅ B) (g : I → (B ⟶ Z)) (h : IsColimit (Cofan.mk Z g)) :
    IsColimit (Cofan.mk Z (fun i => e.hom ≫ g i)) := by
  refine Cofan.IsColimit.mk _ (fun s =>
    Cofan.IsColimit.desc h (fun i => e.inv ≫ s.inj i)) ?_ ?_
  · intro s i
    simpa [Category.assoc] using
      congrArg (fun k => e.hom ≫ k)
        (Cofan.IsColimit.fac h (fun i => e.inv ≫ s.inj i) i)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext h
    intro i
    have hi := hm i
    dsimp at hi
    rw [Cofan.IsColimit.fac h (fun i => e.inv ≫ s.inj i) i]
    simpa [Category.assoc] using congrArg (fun k => e.inv ≫ k) hi

/-- A colimit-preserving functor carries a coproduct cofan to a coproduct cofan, after precomposing
the inclusions with an isomorphism onto the image of the summand. -/
private noncomputable def isColimitCofanMapPrecompose {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {I : Type*} [PreservesColimitsOfShape (Discrete I) F] {A P : C} {B : D}
    (e : B ≅ F.obj A) (ι : I → (A ⟶ P)) (h : IsColimit (Cofan.mk P ι)) :
    IsColimit (Cofan.mk (F.obj P) (fun i => e.hom ≫ F.map (ι i))) :=
  isColimitCofanPrecomposeIso e _
    ((Cofan.isColimitMapCoconeEquiv F _ (Cofan.mk P ι)).toFun (isColimitOfPreserves F h))

/-- The covering of an object by itself, indexed by a single member, is covering. -/
private theorem ofArrows_id_mem {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C) :
    Sieve.ofArrows (fun _ : ULift.{max u v} PUnit => U) (fun _ => 𝟙 U) ∈ J U :=
  J.superset_covering (fun _ g _ => (Sieve.mem_ofArrows_iff ..).mpr
    ⟨ULift.up PUnit.unit, g, by simp⟩) (J.top_mem U)

/-- **A global presentation passes to a slice site.** If a sheaf of modules is the cokernel of a
morphism between coproducts of copies of the structure sheaf, then so is its restriction to the
site over any object.  This is the global half of Stacks 03DF for the quasi-coherent clause of
Stacks 03DL (6).

Nothing is assumed of the site, and the universes of the site are independent of the universe of
the module sections: the restriction functor is applied at the lifted universe at which
`SheafOfModules.HasGlobalPresentation` takes its coproducts, and there restriction does preserve
colimits by `DCAG.SheafOfModules.overFunctor_preservesColimits`.  Restriction also preserves
the zero morphism and commutes with the universe lift, so the whole cokernel diagram travels. -/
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

/-- **A sheaf of modules with a global presentation is quasi-coherent on the site.** The covering
of an object witnessing quasi-coherence may be taken to be the identity, and the global
presentation passes to the slice site by
`DCAG.SheafOfModules.hasGlobalPresentation_over`. -/
theorem isQuasicoherentOnSite_of_hasGlobalPresentation (M : _root_.SheafOfModules.{m} R)
    (h : M.HasGlobalPresentation.{u, v, r, m}) : M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U :=
    ⟨ULift.{max u v} PUnit, fun _ => U, fun _ => 𝟙 U,
      ofArrows_id_mem J U,
      fun _ => hasGlobalPresentation_over M U h⟩

variable [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- **A sheaf of modules with a `SheafOfModules.Presentation` is quasi-coherent on the site.**
Mathlib's encoding of a global presentation is converted to the universal-property one by
`DCAG.SheafOfModules.hasGlobalPresentation_of_presentation`. -/
theorem isQuasicoherentOnSite_of_presentation {M : _root_.SheafOfModules.{r} R}
    (P : M.Presentation) : M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_hasGlobalPresentation M
    (hasGlobalPresentation_of_presentation P)

omit [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}] in
/-- **Mathlib's quasi-coherent data gives quasi-coherence on the site.** A
`SheafOfModules.QuasicoherentData` is a family of objects covering the terminal object together
with a `SheafOfModules.Presentation` of the module restricted to each of them, and
`DCAG.SheafOfModules.hasGlobalPresentation_of_presentation` turns each of those into a
`SheafOfModules.HasGlobalPresentation`.  The index type is moved into the universe of the objects
of the site by `SheafOfModules.QuasicoherentData.shrink`. -/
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

/-- The inverse image of sheaves of modules along a morphism of topoi preserves colimits, being
a left adjoint (Stacks 03D3). -/
@[sga "4 IV 13.6" "special case"]
instance preservesColimitsOfSize_inverseImageModules :
    PreservesColimitsOfSize.{w, w}
      (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (inverseImageAdjDirectImageModules f.toToposHom
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).leftAdjoint_preservesColimits

/-- **The quasi-coherent clause of Stacks 03DO for a module with a global presentation.** The
pullback `f^*F = O_C ⊗_{f⁻¹O_D} f⁻¹F` of Stacks 03D6 (2) of a sheaf of `O_D`-modules admitting a
`SheafOfModules.Presentation` is quasi-coherent.

The presentation is carried along the pullback by
`DCAG.Sheaves.FinitePresentation.presentationPullbackModules`, which is available because
pullback is a left adjoint and carries `O_D` to `O_C`, and the resulting global presentation
makes `f^*F` quasi-coherent by
`DCAG.SheafOfModules.isQuasicoherentOnSite_of_presentation`.

Quasi-coherence of `F` alone does not suffice for this argument, and supplying it is the whole
of what Stacks 03DO (6) adds; see the implementation notes of this file. -/
theorem isQuasicoherentOnSite_pullbackModules_of_presentation
    {F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (P : F.Presentation) :
    ((f.pullbackModules).obj F).IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_presentation
    (presentationPullbackModules f P)

end Global

end DCAG.Sheaves.Quasicoherence

end
