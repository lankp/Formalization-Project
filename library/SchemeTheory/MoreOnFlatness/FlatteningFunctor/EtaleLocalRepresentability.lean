/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/EtaleLocalRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.Descent.AffineFpqcFamilyEffective
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.MoreOnFlatness.Flattening.ImmersionLocalRepresentatives
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.IsoLocusProjectiveSections
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FpqcSheaf
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.PullbackIsomorphism
public import SchemeTheory.MoreOnFlatness.FlatteningInjective
public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveBaseChange
public import SchemeTheory.MoreOnFlatness.PureModules.EtaleChart
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ProperSupport

/-!
# Representability of the isomorphism locus of a module map

Let `f : X ⟶ S` be of finite presentation and `u : F ⟶ G` a surjection of quasi-coherent
modules on `X`, with `F` of finite presentation, flat over `S` and pure relative to `S`.

## Main results

* `DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor`: the functor of the
  schemes over `S` to which the base change of `u` is an isomorphism is represented by a closed
  subscheme of `S`.

## Implementation notes

The functor is represented étale locally on `S`, where an étale chart of `X` has projective
sections.  Since it is an fpqc sheaf with at most one section over each scheme, the local
representatives have a unique descent datum, which is effective because they are affine over the
base.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
* [Stacks Project, Tag 05PD](https://stacks.math.columbia.edu/tag/05PD)
* [Stacks Project, Tag 05PE](https://stacks.math.columbia.edu/tag/05PE)
* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- Let `L ⊣ R`.  If the unit at `M` is a monomorphism and `L φ` is one, then `φ : M ⟶ N` is a
monomorphism. -/
private theorem mono_of_mono_unit_of_mono_map {C E : Type*} [Category C] [Category E]
    {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R) {M N : C} (φ : M ⟶ N)
    [Mono (adj.unit.app M)] [Mono (L.map φ)] : Mono φ := by
  let _ := adj.isRightAdjoint
  have : Mono (adj.unit.app M ≫ R.map (L.map φ)) := inferInstance
  exact mono_of_mono_fac (h := adj.unit.app M ≫ R.map (L.map φ)) (adj.unit.naturality φ)

/-- If the unit `F ⟶ g_* g^* F` is a monomorphism, then an epimorphism `F ⟶ G` is an isomorphism if
and only if its inverse image is. -/
private theorem isIso_iff_isIso_pullback_of_mono_unit {X Y : Scheme.{u}} (g : Y ⟶ X)
    {F G : X.Modules} (φ : F ⟶ G) [Epi φ]
    [Mono ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F)] :
    IsIso φ ↔ IsIso ((Scheme.Modules.pullback g).map φ) := by
  refine ⟨fun _ ↦ Functor.map_isIso _ _, fun h ↦ ?_⟩
  have := h
  have : Mono φ :=
    mono_of_mono_unit_of_mono_map (Scheme.Modules.pullbackPushforwardAdjunction g) φ
  exact isIso_of_mono_of_epi φ

/-- Let `F` be flat over `S` and `g : X' ⟶ X` a flat morphism whose image contains the relative
assassin of `F`.  Then an epimorphism `F ⟶ G` is an isomorphism if and only if its inverse image is.
-/
private theorem isIso_iff_isIso_pullback_of_relativeAssassin_subset_range
    {X' X S : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X) [LocallyOfFiniteType f] [Flat g]
    {F G : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] (φ : F ⟶ G) [Epi φ]
    (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (hAss : DCAG.Divisors.relativeAssassin f F ⊆ Set.range g.base) :
    IsIso φ ↔ IsIso ((Scheme.Modules.pullback g).map φ) := by
  have := mono_pullbackPushforwardUnit_of_relativeAssassin_subset_range f g F hflat hAss
  exact isIso_iff_isIso_pullback_of_mono_unit g φ

/-- If the global sections of `M` are projective over the functions of `T`, then so are those of a
module isomorphic to `M`. -/
private theorem projective_sections_of_iso_overBase {Y T : Scheme.{u}} (q : Y ⟶ T)
    {M N : Y.Modules} (e : M ≅ N)
    (hM : letI : Module Γ(T, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) q.appTop.hom
      Module.Projective Γ(T, ⊤) Γ(M, ⊤)) :
    letI : Module Γ(T, ⊤) Γ(N, ⊤) := Module.compHom Γ(N, ⊤) q.appTop.hom
    Module.Projective Γ(T, ⊤) Γ(N, ⊤) := by
  let _ : Module Γ(T, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) q.appTop.hom
  let _ : Module Γ(T, ⊤) Γ(N, ⊤) := Module.compHom Γ(N, ⊤) q.appTop.hom
  let _ : Module.Projective Γ(T, ⊤) Γ(M, ⊤) := hM
  let eV := asIso (e.hom.app ⊤)
  let eLin : Γ(M, ⊤) ≃ₗ[Γ(T, ⊤)] Γ(N, ⊤) :=
    { toFun := eV.hom.hom
      invFun := eV.inv.hom
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ map_add eV.hom.hom x y
      map_smul' := fun r x ↦ Scheme.Modules.Hom.app_smul e.hom (q.appTop.hom r) x }
  exact Module.Projective.of_equiv' eLin

end AlgebraicGeometry

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

/-- The base change of a module map along a scheme over the base. -/
private noncomputable abbrev baseChangeSituation (D : ModuleMapBaseChangeSituation.{u})
    (T : Over D.S) : ModuleMapBaseChangeSituation.{u} where
  S := T.left
  X := pullback D.f T.hom
  f := pullback.snd D.f T.hom
  F := (Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F
  G := (Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.G
  hom := D.baseChangeMap T
  isQuasicoherentF := DCAG.Modules.isQuasicoherent_pullback _ _ inferInstance
  isQuasicoherentG := DCAG.Modules.isQuasicoherent_pullback _ _ inferInstance

/-- The inverse image of a module map under a morphism to its source. -/
private noncomputable abbrev sourceChangeSituation (D : ModuleMapBaseChangeSituation.{u})
    {X' : Scheme.{u}} (g : X' ⟶ D.X) : ModuleMapBaseChangeSituation.{u} where
  S := D.S
  X := X'
  f := g ≫ D.f
  F := (Scheme.Modules.pullback g).obj D.F
  G := (Scheme.Modules.pullback g).obj D.G
  hom := (Scheme.Modules.pullback g).map D.hom

/-- The base change of a flat module is flat over the new base. -/
private theorem isFlatOver_baseChangeSituation (D : ModuleMapBaseChangeSituation.{u})
    (T : Over D.S) (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F) :
    IsFlatOver (baseChangeSituation D T).f.toLRSHom.toShHom (baseChangeSituation D T).F :=
  @AlgebraicGeometry.modulePullback_isFlatOver _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback D.f T.hom) D.F D.isQuasicoherentF hflat

/-- The base change of `u` to `T` is an isomorphism over `V ⟶ T` if and only if `u` is one over
`V ⟶ T ⟶ S`. -/
private theorem isIsomorphismAfterBaseChange_baseChangeSituation_iff
    (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) (V : Over T.left) :
    (baseChangeSituation D T).IsIsomorphismAfterBaseChange V ↔
      D.IsIsomorphismAfterBaseChange ((Over.map T.hom).obj V) := by
  let h := (IsPullback.of_hasPullback (pullback.snd D.f T.hom) V.hom).paste_horiz
    (IsPullback.of_hasPullback D.f T.hom)
  let e := h.isoPullback
  let ε := (Scheme.Modules.pullbackComp
      (pullback.fst (pullback.snd D.f T.hom) V.hom) (pullback.fst D.f T.hom)) ≪≫
    (Scheme.Modules.pullbackCongr h.isoPullback_hom_fst.symm) ≪≫
    (Scheme.Modules.pullbackComp e.hom (pullback.fst D.f (V.hom ≫ T.hom))).symm
  exact (NatIso.isIso_map_iff ε D.hom).trans
    (Scheme.Modules.isIso_pullback_map_iff_of_isIso e.hom
      ((Scheme.Modules.pullback (pullback.fst D.f (V.hom ≫ T.hom))).map D.hom))

/-- Two presheaves with at most one section over each object are isomorphic if they have sections
over the same objects. -/
private noncomputable def isoOfNonemptyIff {C : Type*} [Category C] (F G : Cᵒᵖ ⥤ Type)
    [∀ X, Subsingleton (F.obj X)] [∀ X, Subsingleton (G.obj X)]
    (h : ∀ X, Nonempty (F.obj (op X)) ↔ Nonempty (G.obj (op X))) : F ≅ G :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x ↦ Classical.choice ((h X.unop).mp ⟨x⟩)
      invFun := fun x ↦ Classical.choice ((h X.unop).mpr ⟨x⟩)
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }) fun _ ↦ by
    ext
    exact Subsingleton.elim _ _

/-- The isomorphism functors of an iterated base change and of the base change along the composite
are isomorphic. -/
private noncomputable def isomorphismFunctorIteratedBaseChangeIso
    (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) (V : Over T.left) :
    (baseChangeSituation (baseChangeSituation D T) V).isomorphismFunctor ≅
      (baseChangeSituation D ((Over.map T.hom).obj V)).isomorphismFunctor := by
  refine isoOfNonemptyIff _ _ fun Q ↦ ?_
  rw [isomorphismFunctor_obj_nonempty_iff, isomorphismFunctor_obj_nonempty_iff,
    isIsomorphismAfterBaseChange_baseChangeSituation_iff,
    isIsomorphismAfterBaseChange_baseChangeSituation_iff,
    isIsomorphismAfterBaseChange_baseChangeSituation_iff]
  change D.IsIsomorphismAfterBaseChange (Over.mk ((Q.hom ≫ V.hom) ≫ T.hom)) ↔
    D.IsIsomorphismAfterBaseChange (Over.mk (Q.hom ≫ V.hom ≫ T.hom))
  rw [Category.assoc]

/-- A presheaf with at most one section over each object is represented by `Y` if `Y` receives at
most one morphism from each object and receives one exactly from the objects with a section. -/
private noncomputable def representableByOfNonemptyIff {C : Type*} [Category C]
    (F : Cᵒᵖ ⥤ Type*) (Y : C) (hF : ∀ X, Subsingleton (F.obj (op X)))
    (hHom : ∀ X, Subsingleton (X ⟶ Y))
    (h : ∀ X, Nonempty (F.obj (op X)) ↔ Nonempty (X ⟶ Y)) : F.RepresentableBy Y := by
  classical
  refine ⟨?_, ?_⟩
  · intro X
    exact
      { toFun := fun g ↦ Classical.choice ((h X).2 ⟨g⟩)
        invFun := fun x ↦ Classical.choice ((h X).1 ⟨x⟩)
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
  · intro X X' a b
    exact @Subsingleton.elim (F.obj (op X)) (hF X) _ _

/-- If the isomorphism functor of a module map is represented by a closed subscheme of the base,
then so is that of each base change. -/
private theorem exists_representation_baseChangeSituation
    (D : ModuleMapBaseChangeSituation.{u}) (W : Over D.S) [IsClosedImmersion W.hom]
    (r : D.isomorphismFunctor.RepresentableBy W) (T : Over D.S) :
    ∃ Z : Over T.left, IsClosedImmersion Z.hom ∧
      Nonempty ((baseChangeSituation D T).isomorphismFunctor.RepresentableBy Z) := by
  let Z := (Over.pullback T.hom).obj W
  have : IsClosedImmersion Z.hom :=
    inferInstanceAs (IsClosedImmersion (pullback.snd W.hom T.hom))
  refine ⟨Z, inferInstance, ⟨representableByOfNonemptyIff
    (baseChangeSituation D T).isomorphismFunctor Z (fun V ↦ inferInstance)
    (fun V ↦ Over.subsingleton_hom_of_mono V Z) fun V ↦ ?_⟩⟩
  change Nonempty (PLift ((baseChangeSituation D T).IsIsomorphismAfterBaseChange V)) ↔ _
  rw [nonempty_plift, nonempty_prop, isIsomorphismAfterBaseChange_baseChangeSituation_iff]
  let adj := Over.mapPullbackAdj T.hom
  exact ⟨fun h ↦ ⟨adj.homEquiv _ _ (r.homEquiv.symm ⟨h⟩)⟩,
    fun ⟨g⟩ ↦ (r.homEquiv ((adj.homEquiv _ _).symm g)).down⟩

/-- Let `W` represent the isomorphism functor over `U ⟶ S`.  A scheme over `U` to which the base
change of `u` is an isomorphism maps to `W` over `S`. -/
private theorem exists_lift_of_localRepresentative (D : ModuleMapBaseChangeSituation.{u})
    {U : Scheme.{u}} (q : U ⟶ D.S) (W : Over U)
    (h : ∀ V : Over U, D.IsIsomorphismAfterBaseChange ((Over.map q).obj V) ↔ Nonempty (V ⟶ W))
    {T : Over D.S} (a : T ⟶ Over.mk q) (hT : D.IsIsomorphismAfterBaseChange T) :
    ∃ b : T ⟶ (Over.map q).obj W, b ≫ AlgebraicGeometry.structureMap q W = a := by
  let V := Over.mk a.left
  let e : (Over.map q).obj V ≅ T := Over.isoMk (Iso.refl _) (by simpa [V] using (Over.w a).symm)
  obtain ⟨b⟩ := (h V).mp (D.isIsomorphismAfterBaseChange_of_hom e.hom hT)
  refine ⟨Over.homMk b.left ?_, Over.OverMorphism.ext (Over.w b)⟩
  change b.left ≫ W.hom ≫ q = T.hom
  rw [← Category.assoc, Over.w b]
  exact Over.w a

variable (D : ModuleMapBaseChangeSituation.{u}) {U V : Scheme.{u}} (q : U ⟶ D.S) (r : V ⟶ D.S)
  (W : Over U) (Z : Over V)

/-- The comparison morphism, over the product of two schemes over `S`, of the representatives over
the two. -/
private noncomputable def localRepresentativeTransition
    (hW : D.IsIsomorphismAfterBaseChange ((Over.map q).obj W))
    (hZ : ∀ T : Over V, D.IsIsomorphismAfterBaseChange ((Over.map r).obj T) ↔
      Nonempty (T ⟶ Z)) :
    (Over.map q).obj W ⨯ Over.mk r ⟶ Over.mk q ⨯ (Over.map r).obj Z :=
  prod.lift (prod.fst ≫ AlgebraicGeometry.structureMap q W)
    (Classical.choose (exists_lift_of_localRepresentative D r Z hZ prod.snd
      (D.isIsomorphismAfterBaseChange_of_hom prod.fst hW)))

/-- The comparison morphism is compatible with the first projections. -/
private theorem localRepresentativeTransition_fst
    (hW : D.IsIsomorphismAfterBaseChange ((Over.map q).obj W))
    (hZ : ∀ T : Over V, D.IsIsomorphismAfterBaseChange ((Over.map r).obj T) ↔
      Nonempty (T ⟶ Z)) :
    localRepresentativeTransition D q r W Z hW hZ ≫ prod.fst =
      prod.fst ≫ AlgebraicGeometry.structureMap q W := by
  simp [localRepresentativeTransition]

/-- The comparison morphism is compatible with the second projections. -/
private theorem localRepresentativeTransition_snd
    (hW : D.IsIsomorphismAfterBaseChange ((Over.map q).obj W))
    (hZ : ∀ T : Over V, D.IsIsomorphismAfterBaseChange ((Over.map r).obj T) ↔
      Nonempty (T ⟶ Z)) :
    localRepresentativeTransition D q r W Z hW hZ ≫ prod.snd ≫
      AlgebraicGeometry.structureMap r Z = prod.snd := by
  simpa [localRepresentativeTransition] using
    Classical.choose_spec (exists_lift_of_localRepresentative D r Z hZ
      (prod.snd : (Over.map q).obj W ⨯ Over.mk r ⟶ Over.mk r)
      (D.isIsomorphismAfterBaseChange_of_hom prod.fst hW))

attribute [local simp] localRepresentativeTransition_fst localRepresentativeTransition_snd

attribute [local instance] mono_structureMap

/-- The comparison isomorphism of the representatives over two schemes over `S`. -/
private noncomputable def localRepresentativeTransitionIso [Mono W.hom] [Mono Z.hom]
    (hW : ∀ T : Over U, D.IsIsomorphismAfterBaseChange ((Over.map q).obj T) ↔ Nonempty (T ⟶ W))
    (hZ : ∀ T : Over V, D.IsIsomorphismAfterBaseChange ((Over.map r).obj T) ↔
      Nonempty (T ⟶ Z)) :
    (Over.map q).obj W ⨯ Over.mk r ≅ Over.mk q ⨯ (Over.map r).obj Z where
  hom := localRepresentativeTransition D q r W Z ((hW W).mpr ⟨𝟙 W⟩) hZ
  inv := (prod.braiding _ _).hom ≫
    localRepresentativeTransition D r q Z W ((hZ Z).mpr ⟨𝟙 Z⟩) hW ≫ (prod.braiding _ _).hom
  hom_inv_id := by
    have := mono_structureMap q W
    refine prod.hom_ext ?_ ?_
    · refine (cancel_mono (AlgebraicGeometry.structureMap q W)).mp ?_
      simp [localRepresentativeTransition_fst, localRepresentativeTransition_snd]
    · simp [localRepresentativeTransition_fst, localRepresentativeTransition_snd]
  inv_hom_id := by
    have := mono_structureMap r Z
    refine prod.hom_ext ?_ ?_
    · simp [localRepresentativeTransition_fst, localRepresentativeTransition_snd]
    · refine (cancel_mono (AlgebraicGeometry.structureMap r Z)).mp ?_
      simp [localRepresentativeTransition_fst, localRepresentativeTransition_snd]

variable (D : ModuleMapBaseChangeSituation.{u}) {I : Type u} {U : I → Scheme.{u}}
  (q : ∀ i, U i ⟶ D.S) (W : ∀ i, Over (U i))

/-- The representatives over the members of a family over `S` with their comparison isomorphisms are
a descent datum. -/
private noncomputable def localRepresentativeDescentData [∀ i, Mono (W i).hom]
    (h : ∀ i, ∀ T : Over (U i),
      D.IsIsomorphismAfterBaseChange ((Over.map (q i)).obj T) ↔ Nonempty (T ⟶ W i)) :
    AlgebraicGeometry.DescentData q where
  obj := W
  gluing i j := Over.isoMk
    (localRepresentativeTransitionIso D (q i) (q j) (W i) (W j) (h i) (h j)) (by
      refine prod.hom_ext ?_ ?_ <;>
        simp [localRepresentativeTransitionIso, localRepresentativeTransition_fst,
          localRepresentativeTransition_snd])
  cocycle i j k := by
    change prod.map (localRepresentativeTransition D (q i) (q j) (W i) (W j)
      ((h i (W i)).mpr ⟨𝟙 _⟩) (h j)) (𝟙 _) ≫
      prodMapLastTwo (localRepresentativeTransition D (q j) (q k) (W j) (W k)
        ((h j (W j)).mpr ⟨𝟙 _⟩) (h k)) =
      prodMapFirstThird (localRepresentativeTransition D (q i) (q k) (W i) (W k)
        ((h i (W i)).mpr ⟨𝟙 _⟩) (h k))
    have := mono_structureMap (q k) (W k)
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_
    · simp [prodMapLastTwo, prodMapFirstThird, localRepresentativeTransition_fst,
        localRepresentativeTransition_snd]
    · simp [prodMapLastTwo, prodMapFirstThird, localRepresentativeTransition_fst,
        localRepresentativeTransition_snd]
    · refine (cancel_mono (AlgebraicGeometry.structureMap (q k) (W k))).mp ?_
      simp [prodMapLastTwo, prodMapFirstThird, localRepresentativeTransition_fst,
        localRepresentativeTransition_snd]

/-- Closed subschemes representing the isomorphism functor over the members of an fpqc covering of
`S` come from a closed subscheme of `S`. -/
private theorem exists_closedImmersion_of_localRepresentatives
    (hq : Presieve.ofArrows U q ∈ Scheme.fpqcPrecoverage D.S) [∀ i, IsClosedImmersion (W i).hom]
    (h : ∀ i, ∀ T : Over (U i),
      D.IsIsomorphismAfterBaseChange ((Over.map (q i)).obj T) ↔ Nonempty (T ⟶ W i)) :
    ∃ Z : Over D.S, IsClosedImmersion Z.hom ∧
      ∀ i, Nonempty ((Over.pullback (q i)).obj Z ≅ W i) := by
  let d := localRepresentativeDescentData D q W h
  obtain ⟨Z, ⟨e⟩⟩ := AlgebraicGeometry.DescentData.isFamilyEffective_of_isAffineHom q hq d
    fun i ↦ inferInstanceAs (IsAffineHom (W i).hom)
  let ei (i : I) : (Over.pullback (q i)).obj Z ≅ W i :=
    (eqToIso ((AlgebraicGeometry.canonicalFamilyDescentFunctor q).obj Z i)).symm ≪≫
      (AlgebraicGeometry.DescentData.evaluation i).mapIso e
  refine ⟨Z, ?_, fun i ↦ ⟨ei i⟩⟩
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (P := @IsClosedImmersion) hq ?_
  rintro V' g' _ ⟨i⟩
  have : IsIso (ei i).hom.left := Functor.map_isIso (Over.forget (U i)) (ei i).hom
  have hw := Over.w (ei i).hom
  change (ei i).hom.left ≫ (W i).hom = pullback.snd Z.hom (q i) at hw
  rw [← hw]
  infer_instance

/-- A scheme `Z` over `S` whose base changes to the members of an fpqc covering represent the
isomorphism functor there represents it over `S`. -/
private theorem representableBy_of_fpqcLocalRepresentatives
    (hq : Presieve.ofArrows U q ∈ Scheme.fpqcPrecoverage D.S)
    (h : ∀ i, ∀ T : Over (U i),
      D.IsIsomorphismAfterBaseChange ((Over.map (q i)).obj T) ↔ Nonempty (T ⟶ W i))
    (Z : Over D.S) [Mono Z.hom] (e : ∀ i, (Over.pullback (q i)).obj Z ≅ W i) :
    Nonempty (D.isomorphismFunctor.RepresentableBy Z) := by
  classical
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp D.isomorphismFunctor_isSheaf_fpqc
  have hZ : Presieve.IsSheaf (Scheme.fpqcTopology.over D.S) (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  refine ⟨representableByOfNonemptyIff D.isomorphismFunctor Z (fun T ↦ inferInstance)
    (fun T ↦ Over.subsingleton_hom_of_mono T Z) fun T ↦ ?_⟩
  let Q (i : I) := (Over.map (q i)).obj ((Over.pullback (q i)).obj T)
  let a (i : I) : Q i ⟶ T := overBaseChangeProjection (q i) T
  have ha : Sieve.ofArrows Q a ∈ (Scheme.fpqcTopology.over D.S) T :=
    overBaseChangeProjection_covering q hq T
  rw [nonempty_iff_forall_of_subsingleton_sheaf D.isomorphismFunctor hF
      (fun T ↦ inferInstance) Q a ha,
    show Nonempty (T ⟶ Z) ↔ ∀ i, Nonempty (Q i ⟶ Z) from
      nonempty_iff_forall_of_subsingleton_sheaf (yoneda.obj Z) hZ
        (fun T' ↦ Over.subsingleton_hom_of_mono T' Z) Q a ha]
  refine forall_congr' fun i ↦ ?_
  change Nonempty (PLift (D.IsIsomorphismAfterBaseChange (Q i))) ↔ Nonempty (Q i ⟶ Z)
  rw [nonempty_plift, nonempty_prop, h i ((Over.pullback (q i)).obj T)]
  let adj := Over.mapPullbackAdj (q i)
  exact ⟨fun ⟨g⟩ ↦ ⟨(adj.homEquiv _ _).symm (g ≫ (e i).inv)⟩,
    fun ⟨g⟩ ↦ ⟨adj.homEquiv _ _ g ≫ (e i).hom⟩⟩

/-- If the isomorphism functor is represented by closed subschemes over the members of an fpqc
covering of `S`, then it is represented by a closed subscheme of `S`. -/
private theorem exists_representation_of_fpqcLocalRepresentatives
    (hq : Presieve.ofArrows U q ∈ Scheme.fpqcPrecoverage D.S) [∀ i, IsClosedImmersion (W i).hom]
    (h : ∀ i, ∀ T : Over (U i),
      D.IsIsomorphismAfterBaseChange ((Over.map (q i)).obj T) ↔ Nonempty (T ⟶ W i)) :
    ∃ Z : Over D.S, IsClosedImmersion Z.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy Z) := by
  classical
  obtain ⟨Z, hZ, e⟩ := exists_closedImmersion_of_localRepresentatives D q W hq h
  have := hZ
  exact ⟨Z, hZ, representableBy_of_fpqcLocalRepresentatives D q W hq h Z
    fun i ↦ Classical.choice (e i)⟩

/-- If every point of `S` has an étale neighbourhood over which the isomorphism functor is
represented by a closed subscheme, then it is represented by a closed subscheme of `S`. -/
private theorem exists_representation_of_etaleLocalRepresentation
    (D : ModuleMapBaseChangeSituation.{u})
    (hlocal : ∀ s : D.S, ∃ N : AlgebraicGeometry.EtaleNeighborhood D.S s,
      ∃ W : Over N.scheme, IsClosedImmersion W.hom ∧
        Nonempty
          ((baseChangeSituation D (Over.mk N.toBase)).isomorphismFunctor.RepresentableBy W)) :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) := by
  classical
  choose N W hclosed hrepr using hlocal
  have (s : D.S) : IsClosedImmersion (W s).hom := hclosed s
  have hcover : Presieve.ofArrows (fun s ↦ (N s).scheme) (fun s ↦ (N s).toBase) ∈
      Scheme.fpqcPrecoverage D.S := by
    refine Scheme.fppfPrecoverage_le_fpqcPrecoverage _ ((Scheme.ofArrows_mem_precoverage_iff _).mpr
      ⟨fun s ↦ ⟨s, (N s).point, (N s).map_point⟩, fun s ↦ ⟨inferInstance, inferInstance⟩⟩)
  refine exists_representation_of_fpqcLocalRepresentatives D (fun s ↦ (N s).toBase) W hcover
    fun s T ↦ ?_
  let rs := Classical.choice (hrepr s)
  refine (isIsomorphismAfterBaseChange_baseChangeSituation_iff D
    (Over.mk (N s).toBase) T).symm.trans ?_
  exact ⟨fun hh ↦ ⟨rs.homEquiv.symm ⟨hh⟩⟩, fun ⟨g⟩ ↦ (rs.homEquiv g).down⟩

/-- Let `g : X' ⟶ X` be a morphism whose image contains the points of the relative assassin of `F`
over the image of `T ⟶ S`.  Then the image of its base change to `T` contains the relative assassin
of the base change of `F`. -/
private theorem relativeAssassin_subset_range_compBaseChangeMap
    (D : ModuleMapBaseChangeSituation.{u}) [LocallyOfFiniteType D.f] {X' : Scheme.{u}}
    (g : X' ⟶ D.X) (T : Over D.S) (hAss : ∀ x ∈ DCAG.Divisors.relativeAssassin D.f D.F,
      D.f.base x ∈ Set.range T.hom.base → x ∈ Set.range g.base) :
    DCAG.Divisors.relativeAssassin (pullback.snd D.f T.hom)
        ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F) ⊆
      Set.range (AlgebraicGeometry.compBaseChangeMap D.f g T.hom).base := by
  intro x hx
  obtain ⟨y, hy⟩ := hAss _ ((mem_relativeAssassin_pullback_iff D.f T.hom D.F x).mp hx).1
    ⟨pullback.snd D.f T.hom x, (congrArg (fun z : pullback D.f T.hom ⟶ D.S ↦ z.base x)
      (pullback.condition (f := D.f) (g := T.hom))).symm⟩
  obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
    (AlgebraicGeometry.isPullback_baseChangeMap D.f g T.hom).flip y x hy
  exact ⟨z, hz⟩

/-- Let `F` be flat over `S` and `g : X' ⟶ X` a flat morphism whose image contains the points of the
relative assassin of `F` over the image of `T ⟶ S`.  Then the base change of `u` to `T` is an
isomorphism if and only if that of its inverse image on `X'` is. -/
private theorem isIso_sourceChange_iff_of_relativeAssassin_over_range
    (D : ModuleMapBaseChangeSituation.{u}) [LocallyOfFiniteType D.f] [D.F.IsFinitePresentation]
    [Epi D.hom] {X' : Scheme.{u}} (g : X' ⟶ D.X) [Flat g]
    (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F) (T : Over D.S)
    (hAss : ∀ x ∈ DCAG.Divisors.relativeAssassin D.f D.F,
      D.f.base x ∈ Set.range T.hom.base → x ∈ Set.range g.base) :
    D.IsIsomorphismAfterBaseChange T ↔
      (sourceChangeSituation D g).IsIsomorphismAfterBaseChange T := by
  let k := AlgebraicGeometry.compBaseChangeMap D.f g T.hom
  have : Flat k := AlgebraicGeometry.flat_baseChangeMap D.f g T.hom
  have : Epi (D.baseChangeMap T) :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).map D.hom))
  have : ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F).IsFinitePresentation :=
    DCAG.Modules.isFinitePresentation_pullback _ _ inferInstance
  have : ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F).IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation
      ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F)
  have hkfst : k ≫ pullback.fst D.f T.hom = pullback.fst (g ≫ D.f) T.hom ≫ g :=
    pullback.lift_fst _ _ _
  let e := (Scheme.Modules.pullbackComp k (pullback.fst D.f T.hom)) ≪≫
    (Scheme.Modules.pullbackCongr hkfst) ≪≫
    (Scheme.Modules.pullbackComp (pullback.fst (g ≫ D.f) T.hom) g).symm
  exact (AlgebraicGeometry.isIso_iff_isIso_pullback_of_relativeAssassin_subset_range
    (pullback.snd D.f T.hom) k (D.baseChangeMap T)
      (isFlatOver_baseChangeSituation D T hflat)
      (relativeAssassin_subset_range_compBaseChangeMap D g T hAss)).trans
        (NatIso.isIso_map_iff e D.hom)

/-- Let `F` be flat over `S`, `V` an open of `S` and `g : X' ⟶ X` a flat morphism whose image
contains the points of the relative assassin of `F` over `V`.  If the isomorphism functor of the
inverse image of `u` on `X'` is represented by a closed subscheme of `S`, then that of `u` is
represented over `V` by a closed subscheme. -/
private theorem exists_representation_on_open_of_sourceChange
    (D : ModuleMapBaseChangeSituation.{u}) [LocallyOfFiniteType D.f] [D.F.IsFinitePresentation]
    [Epi D.hom] {X' : Scheme.{u}} (g : X' ⟶ D.X) [Flat g]
    (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F) (V : D.S.Opens)
    (hAss : ∀ x ∈ DCAG.Divisors.relativeAssassin D.f D.F,
      D.f.base x ∈ V → x ∈ Set.range g.base)
    (W : Over D.S) [IsClosedImmersion W.hom]
    (r : (sourceChangeSituation D g).isomorphismFunctor.RepresentableBy W) :
    ∃ Z : Over V.toScheme, IsClosedImmersion Z.hom ∧
      Nonempty ((baseChangeSituation D (Over.mk V.ι)).isomorphismFunctor.RepresentableBy Z) := by
  obtain ⟨Z, hZ, ⟨rZ⟩⟩ :=
    exists_representation_baseChangeSituation (sourceChangeSituation D g) W r (Over.mk V.ι)
  have heq (T : Over V.toScheme) :
      (baseChangeSituation D (Over.mk V.ι)).IsIsomorphismAfterBaseChange T ↔
      (baseChangeSituation (sourceChangeSituation D g)
        (Over.mk V.ι)).IsIsomorphismAfterBaseChange T := by
    rw [isIsomorphismAfterBaseChange_baseChangeSituation_iff,
      isIsomorphismAfterBaseChange_baseChangeSituation_iff]
    refine isIso_sourceChange_iff_of_relativeAssassin_over_range D g hflat _ fun x hx hbase ↦ ?_
    obtain ⟨t, ht⟩ := hbase
    exact hAss x hx (ht ▸ (T.hom.base t).property)
  refine ⟨Z, hZ, ⟨rZ.ofIso (isoOfNonemptyIff _ _ fun T ↦ ?_).symm⟩⟩
  rw [isomorphismFunctor_obj_nonempty_iff, isomorphismFunctor_obj_nonempty_iff]
  exact heq T

/-- Let `X' ⟶ X` be a morphism of affine schemes over `S' ⟶ S`.  If the sections of the inverse
image of `F` on `X'` are projective over the functions of `S'`, then the isomorphism functor of the
inverse image on `X'` of the base change of `u` to `S'` is represented by a closed subscheme of
`S'`. -/
private theorem exists_representation_sourceChange_of_projective
    (D : ModuleMapBaseChangeSituation.{u}) [Epi D.hom] (T : Over D.S) {X' : Scheme.{u}}
    [IsAffine X'] [IsAffine T.left] (p : X' ⟶ T.left) (g : X' ⟶ D.X)
    (hcomm : g ≫ D.f = p ≫ T.hom) (hproj : let N := Γ((Scheme.Modules.pullback g).obj D.F, ⊤)
      letI : Module Γ(T.left, ⊤) N := Module.compHom N p.appTop.hom
      Module.Projective Γ(T.left, ⊤) N) :
    ∃ W : Over T.left, IsClosedImmersion W.hom ∧ Nonempty
      ((sourceChangeSituation (baseChangeSituation D T)
        (pullback.lift g p hcomm)).isomorphismFunctor.RepresentableBy W) := by
  let k : X' ⟶ (baseChangeSituation D T).X := pullback.lift g p hcomm
  let E := sourceChangeSituation (baseChangeSituation D T) k
  have : IsAffine E.X := ‹IsAffine X'›
  have : IsAffine E.S := ‹IsAffine T.left›
  have : Epi (baseChangeSituation D T).hom :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback (pullback.fst D.f T.hom)).map D.hom))
  have : Epi E.hom :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback k).map (baseChangeSituation D T).hom))
  refine isomorphismFunctor_representableBy_closedImmersion_of_projective_sections E ?_
  let N := (Scheme.Modules.pullback k).obj (baseChangeSituation D T).F
  change let : Module Γ(T.left, ⊤) Γ(N, ⊤) :=
      Module.compHom _ (k ≫ pullback.snd D.f T.hom).appTop.hom
    Module.Projective Γ(T.left, ⊤) Γ(N, ⊤)
  rw [show k ≫ pullback.snd D.f T.hom = p from pullback.lift_snd _ _ _]
  exact AlgebraicGeometry.projective_sections_of_iso_overBase p
    (((Scheme.Modules.pullbackComp k (pullback.fst D.f T.hom)) ≪≫
      Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app D.F).symm hproj

/-- Let `F` be flat over `S` and pure relative to `S`.  Every point of `S` has an étale
neighbourhood over which the isomorphism functor of `u` is represented by a closed subscheme. -/
private theorem exists_etaleLocalRepresentation (D : ModuleMapBaseChangeSituation.{u})
    [LocallyOfFinitePresentation D.f] [QuasiCompact D.f] [QuasiSeparated D.f]
    [D.F.IsFinitePresentation] [D.F.IsFiniteType] [Epi D.hom]
    (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F)
    (hpure : AlgebraicGeometry.IsPureRelative D.f D.F) (s : D.S) :
    ∃ N : AlgebraicGeometry.EtaleNeighborhood D.S s,
      ∃ W : Over N.scheme, IsClosedImmersion W.hom ∧
        Nonempty
          ((baseChangeSituation D (Over.mk N.toBase)).isomorphismFunctor.RepresentableBy W) := by
  obtain ⟨U, X', p, g, hcomm, hUa, hXa, hgE, -, -, hproj, WO, -, hWOmem, hWOsub⟩ :=
    AlgebraicGeometry.exists_chart_affineOpen_fibrewiseContainment_of_isPureAlong D.f D.F s
      (fun x ↦ hflat (D.f.fiberι s x)) (hpure s)
  have : IsAffine (Over.mk U.toBase).left := hUa
  have : IsAffine X' := hXa
  have : Etale g := hgE
  let DU := baseChangeSituation D (Over.mk U.toBase)
  let k : X' ⟶ DU.X := pullback.lift g p hcomm
  have : Etale k := AlgebraicGeometry.etale_pullback_lift_of_etale D.f U.toBase g p hcomm
  have : LocallyOfFinitePresentation DU.f :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd D.f U.toBase))
  have : DU.F.IsFinitePresentation := DCAG.Modules.isFinitePresentation_pullback _ _ inferInstance
  have : Epi DU.hom :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback (pullback.fst D.f U.toBase)).map D.hom))
  have hflatU := isFlatOver_baseChangeSituation D (Over.mk U.toBase) hflat
  obtain ⟨W, hW, ⟨rW⟩⟩ :=
    exists_representation_sourceChange_of_projective D (Over.mk U.toBase) p g hcomm hproj
  have : IsClosedImmersion W.hom := hW
  have hAss : ∀ x ∈ DCAG.Divisors.relativeAssassin DU.f DU.F,
      DU.f.base x ∈ WO → x ∈ Set.range k.base := by
    intro x hx hxWO
    obtain ⟨t, y, hy, rfl⟩ := (DCAG.Divisors.mem_relativeAssassin _ _ _).mp hx
    exact hWOsub (DU.f.apply_fiberι t y ▸ hxWO) hy
  obtain ⟨Z, hZ, ⟨rZ⟩⟩ :=
    exists_representation_on_open_of_sourceChange DU k hflatU WO hAss W rW
  exact ⟨{ scheme := WO.toScheme
           point := ⟨U.point, hWOmem⟩
           toBase := WO.ι ≫ U.toBase
           map_point := U.map_point }, Z, hZ,
    ⟨rZ.ofIso (isomorphismFunctorIteratedBaseChangeIso D (Over.mk U.toBase) (Over.mk WO.ι))⟩⟩

end DCAG.Flatness.ModuleMapBaseChangeSituation

namespace DCAG.Flatness

/-- Let `X ⟶ S` be of finite presentation and `u : F ⟶ G` a surjection of quasi-coherent modules on
`X`, with `F` of finite presentation, flat over `S` and pure relative to `S`.  The functor of the
schemes over `S` to which the base change of `u` is an isomorphism is represented by a closed
subscheme of `S`. -/
@[stacks 05PF "representability by a closed subscheme"]
theorem exists_closedImmersion_representableBy_isomorphismFunctor
    (D : ModuleMapBaseChangeSituation.{u})
    [LocallyOfFinitePresentation D.f] [QuasiCompact D.f] [QuasiSeparated D.f]
    [D.F.IsFinitePresentation] [D.F.IsFiniteType] [Epi D.hom]
    (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F)
    (hpure : AlgebraicGeometry.IsPureRelative D.f D.F) :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) :=
  ModuleMapBaseChangeSituation.exists_representation_of_etaleLocalRepresentation D
    (ModuleMapBaseChangeSituation.exists_etaleLocalRepresentation D hflat hpure)

end DCAG.Flatness
