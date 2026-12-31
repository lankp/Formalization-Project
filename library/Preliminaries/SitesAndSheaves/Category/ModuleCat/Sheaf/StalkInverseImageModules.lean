/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkInverseImageModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.StalkTransportedStructure

/-!
# The stalk of an inverse image of sheaves of modules

Let `g : Sh(C) ⟶ Sh(D)` be a morphism of topoi, `O` a sheaf of rings on `D`, and `Φ` and `Ψ`
points of `C` and `D` with an isomorphism `Ψ⁻¹ ≅ g⁻¹ ⋙ Φ⁻¹` of stalk functors on sheaves of sets.
Then `G_Ψ ≅ (g⁻¹G)_Φ` for every sheaf of `O`-modules `G`, semilinearly over `O_Ψ ≅ (g⁻¹O)_Φ`.

## Main definitions

* `DCAG.Sheaves.StalkTransport.ringGerm`: the map from sections of a sheaf of rings to the stalk.
* `DCAG.Sheaves.StalkInverseImage.stalkRingEquiv`: the isomorphism `O_Ψ ≅ (g⁻¹O)_Φ`.
* `DCAG.Sheaves.StalkInverseImage.stalkAddEquiv`: the isomorphism `G_Ψ ≅ (g⁻¹G)_Φ`.

## Main results

* `DCAG.Sheaves.StalkInverseImage.stalkAddEquiv_smul`: the isomorphism of modules is semilinear.
* `DCAG.Sheaves.StalkInverseImage.stalkAddEquiv_naturality`: it is natural in `G`.
* `DCAG.Sheaves.ToposPullback.ringAddObj_pullbackRingSheaf`,
  `DCAG.Sheaves.ToposPullback.ringMulObj_pullbackRingSheaf`: the ring operations of `g⁻¹O`, read
  through a functor `P` that preserves finite products, are those of `O` read through `g⁻¹ ⋙ P`.

## Implementation notes

For a morphism of sites the isomorphism of stalk functors is part of Stacks 00YA (2); here it is
given.

## References

* [Stacks Project, Tag 05V1](https://stacks.math.columbia.edu/tag/05V1)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 04EH](https://stacks.math.columbia.edu/tag/04EH)
* [Stacks Project, Tag 00YA](https://stacks.math.columbia.edu/tag/00YA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

/- With this instance the search for the product of two sheaves of sets of sheaves of rings
looks for limits of presheaves of rings and does not end in time. -/
attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

namespace DCAG.Sheaves.StalkTransport

universe w v u

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (Φ : J.Point.{w}) (R : Sheaf J RingCat.{w})

/-- The map from the sections of a sheaf of rings over a neighborhood `(U, z)` of the point to the
stalk, as a ring homomorphism. -/
def ringGerm (U : C) (z : Φ.fiber.obj U) :
    R.obj.obj (op U) →+* (Φ.presheafFiber (A := RingCat.{w})).obj R.obj :=
  (Φ.toPresheafFiber U z R.obj).hom

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of the stalk of the sheaf of sets with the stalk of the sheaf of rings maps germs
to germs. -/
lemma ringStalkComparison_ringGerm (U : C) (z : Φ.fiber.obj U)
    (s : (Sheaf.ringSheaf R).obj.obj (op U)) :
    ringStalkComparison Φ R (Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj s) =
      ringGerm Φ R U z s :=
  ringStalkComparison_germ Φ R U z s

omit [LocallySmall.{w} C] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The first projection maps the germ of a section of the product to the germ of its first
component. -/
lemma map_fst_toPresheafFiber_ring (U : C) (z : Φ.fiber.obj U)
    (p : (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj.obj (op U)) :
    (Φ.sheafFiber (A := Type w)).map (prod.fst : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _)
        (Φ.toPresheafFiber U z (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj p) =
      Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj
        ((prod.fst : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom.app (op U) p) :=
  Φ.toPresheafFiber_naturality_apply
    (prod.fst : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom U z p

omit [LocallySmall.{w} C] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The second projection maps the germ of a section of the product to the germ of its second
component. -/
lemma map_snd_toPresheafFiber_ring (U : C) (z : Φ.fiber.obj U)
    (p : (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj.obj (op U)) :
    (Φ.sheafFiber (A := Type w)).map (prod.snd : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _)
        (Φ.toPresheafFiber U z (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj p) =
      Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj
        ((prod.snd : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom.app (op U) p) :=
  Φ.toPresheafFiber_naturality_apply
    (prod.snd : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom U z p

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Two germs of a sheaf of rings come from one section of its product with itself. -/
private lemma exists_germ_pair_ring
    (x y : (Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf R)) :
    ∃ (U : C) (z : Φ.fiber.obj U) (p : (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj.obj (op U)),
      x = Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj
        ((prod.fst : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom.app (op U) p) ∧
      y = Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj
        ((prod.snd : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ _).hom.app (op U) p) ∧
      ∀ f : Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R ⟶ Sheaf.ringSheaf R,
        (Φ.sheafFiber (A := Type w)).map f (Functor.prodObjMk x y) =
          Φ.toPresheafFiber U z (Sheaf.ringSheaf R).obj (f.hom.app (op U) p) := by
  obtain ⟨U, z, p, hp⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (Sheaf.ringSheaf R ⨯ Sheaf.ringSheaf R).obj)
    (Functor.prodObjMk (P := Φ.sheafFiber (A := Type w)) x y)
  refine ⟨U, z, p, ?_, ?_, fun f ↦ ?_⟩
  · rw [← map_fst_toPresheafFiber_ring Φ R U z p, hp, Functor.map_fst_prodObjMk]
  · rw [← map_snd_toPresheafFiber_ring Φ R U z p, hp, Functor.map_snd_prodObjMk]
  · rw [← hp]
    exact Φ.toPresheafFiber_naturality_apply f.hom U z p

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of stalks of a sheaf of rings is additive. -/
lemma ringStalkComparison_ringAddObj
    (x y : (Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf R)) :
    ringStalkComparison Φ R (Sheaf.ringAddObj R (Φ.sheafFiber (A := Type w)) x y) =
      ringStalkComparison Φ R x + ringStalkComparison Φ R y := by
  obtain ⟨U, z, p, hx, hy, hf⟩ := exists_germ_pair_ring Φ R x y
  rw [Sheaf.ringAddObj, hf, hx, hy, ringStalkComparison_ringGerm, ringStalkComparison_ringGerm,
    ringStalkComparison_ringGerm]
  exact map_add (ringGerm Φ R U z) _ _

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of stalks of a sheaf of rings is multiplicative. -/
lemma ringStalkComparison_ringMulObj
    (x y : (Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf R)) :
    ringStalkComparison Φ R (Sheaf.ringMulObj R (Φ.sheafFiber (A := Type w)) x y) =
      ringStalkComparison Φ R x * ringStalkComparison Φ R y := by
  obtain ⟨U, z, p, hx, hy, hf⟩ := exists_germ_pair_ring Φ R x y
  rw [Sheaf.ringMulObj, hf, hx, hy, ringStalkComparison_ringGerm, ringStalkComparison_ringGerm,
    ringStalkComparison_ringGerm]
  exact map_mul (ringGerm Φ R U z) _ _

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of stalks of a sheaf of rings is bijective. -/
lemma bijective_ringStalkComparison : Function.Bijective (ringStalkComparison Φ R) := by
  have h : IsIso ((Φ.presheafFiberCompIso (forget RingCat.{w})).hom.app R.obj) := inferInstance
  exact (isIso_iff_bijective _).1 h

variable (G : SheafOfModules.{w} R)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The comparison of stalks of a sheaf of modules is bijective. -/
lemma bijective_moduleStalkComparison :
    Function.Bijective (moduleStalkComparison Φ R G) := by
  have h : IsIso ((Φ.presheafFiberCompIso (forget AddCommGrpCat.{w})).hom.app G.val.presheaf) :=
    inferInstance
  exact (isIso_iff_bijective _).1 h

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The comparison of stalks of a sheaf of modules is natural. -/
lemma moduleStalkComparison_naturality {G G' : SheafOfModules.{w} R} (α : G ⟶ G')
    (m : (Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf R G)) :
    moduleStalkComparison Φ R G'
        ((Φ.sheafFiber (A := Type w)).map ((Sheaf.moduleSheafFunctor R).map α) m) =
      (DCAG.sheafModuleFiber Φ R).map α (moduleStalkComparison Φ R G m) :=
  ConcreteCategory.congr_hom
    ((Φ.presheafFiberCompIso (forget AddCommGrpCat.{w})).hom.naturality
      ((PresheafOfModules.toPresheaf R.obj).map ((SheafOfModules.forget R).map α))) m

end DCAG.Sheaves.StalkTransport

namespace DCAG.Sheaves.ToposPullback

open CategoryTheory.Sheaf

universe t ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'})

/-- If the operation `f'` on the inverse image corresponds to the operation `f` on `O`, then `f'`
read through `P` is `f` read through `Φ ⋙ P`. -/
private lemma map_prodObjMk_pullbackRingSheaf (P : Sheaf J (Type ww) ⥤ Type t)
    [PreservesFiniteProducts P] (f : Sheaf.ringSheaf O ⨯ Sheaf.ringSheaf O ⟶ Sheaf.ringSheaf O)
    (f' : Sheaf.ringSheaf (pullbackRingSheaf J Φ O) ⨯ Sheaf.ringSheaf (pullbackRingSheaf J Φ O) ⟶
      Sheaf.ringSheaf (pullbackRingSheaf J Φ O))
    (h : Φ.map f = prodComparison Φ _ _ ≫ f') (x y : P.obj (Φ.obj (Sheaf.ringSheaf O))) :
    P.map f' (Functor.prodObjMk (P := P) x y) =
      (Φ ⋙ P).map f (Functor.prodObjMk (P := Φ ⋙ P) x y) := by
  have : PreservesFiniteProducts (Φ ⋙ P) := inferInstance
  refine Eq.symm (Eq.trans (congrArg
    (fun n ↦ P.map n (Functor.prodObjMk (P := Φ ⋙ P) x y)) h) ?_)
  refine Eq.trans (P.map_comp_apply _ _ _) ?_
  congr 1
  exact (Functor.map_prodComparison_apply _ _ _ _).trans
    (congrArg₂ _ (Functor.map_fst_prodObjMk _ _) (Functor.map_snd_prodObjMk _ _))

/-- The addition of the inverse image of `O` along `Φ`, read through `P`, is the addition of `O`
read through `Φ ⋙ P`. -/
lemma ringAddObj_pullbackRingSheaf (P : Sheaf J (Type ww) ⥤ Type t)
    [PreservesFiniteProducts P] (x y : P.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringAddObj (pullbackRingSheaf J Φ O) P x y = Sheaf.ringAddObj O (Φ ⋙ P) x y :=
  map_prodObjMk_pullbackRingSheaf J Φ O P _ _ (ringAdd_map_aux' J Φ O) x y

/-- The multiplication of the inverse image of `O` along `Φ`, read through `P`, is the
multiplication of `O` read through `Φ ⋙ P`. -/
lemma ringMulObj_pullbackRingSheaf (P : Sheaf J (Type ww) ⥤ Type t)
    [PreservesFiniteProducts P] (x y : P.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringMulObj (pullbackRingSheaf J Φ O) P x y = Sheaf.ringMulObj O (Φ ⋙ P) x y :=
  map_prodObjMk_pullbackRingSheaf J Φ O P _ _ (ringMul_map_aux' J Φ O) x y

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.StalkInverseImage

open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.StalkTransport

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [LocallySmall.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
  (g : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w)))
  [PreservesFiniteLimits g.inverseImage]
  (O : Sheaf K RingCat.{w}) (Φ : J.Point.{w}) (Ψ : K.Point.{w})
  (e : Ψ.sheafFiber (A := Type w) ≅ g.inverseImage ⋙ Φ.sheafFiber (A := Type w))

omit [LocallySmall.{w} D] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of stalks of `g⁻¹O` at `Φ` is additive for the addition of `O`. -/
private lemma ringCmp_add
    (x y : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf O)) :
    ringStalkComparison Φ (inverseImageRingSheaf g O)
        (Sheaf.ringAddObj O (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)) x y) =
      ringStalkComparison Φ (inverseImageRingSheaf g O) x +
        ringStalkComparison Φ (inverseImageRingSheaf g O) y :=
  (congrArg (ringStalkComparison Φ (inverseImageRingSheaf g O))
      (ringAddObj_pullbackRingSheaf J g.inverseImage O
        (Φ.sheafFiber (A := Type w)) x y).symm).trans
    (ringStalkComparison_ringAddObj Φ (inverseImageRingSheaf g O) x y)

omit [LocallySmall.{w} D] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The comparison of stalks of `g⁻¹O` at `Φ` is multiplicative for the multiplication of `O`. -/
private lemma ringCmp_mul
    (x y : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf O)) :
    ringStalkComparison Φ (inverseImageRingSheaf g O)
        (Sheaf.ringMulObj O (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)) x y) =
      ringStalkComparison Φ (inverseImageRingSheaf g O) x *
        ringStalkComparison Φ (inverseImageRingSheaf g O) y :=
  (congrArg (ringStalkComparison Φ (inverseImageRingSheaf g O))
      (ringMulObj_pullbackRingSheaf J g.inverseImage O
        (Φ.sheafFiber (A := Type w)) x y).symm).trans
    (ringStalkComparison_ringMulObj Φ (inverseImageRingSheaf g O) x y)

/-- The map `O_Ψ ⟶ (g⁻¹O)_Φ` that the isomorphism of stalk functors gives. -/
def stalkRingMap : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj →
    (Φ.presheafFiber (A := RingCat.{w})).obj (inverseImageRingSheaf g O).obj :=
  fun r ↦ ringStalkComparison Φ (inverseImageRingSheaf g O)
    (e.hom.app (Sheaf.ringSheaf O)
      ((Equiv.ofBijective _ (bijective_ringStalkComparison Ψ O)).symm r))

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
  [PreservesFiniteLimits g.inverseImage] in
/-- The value of `stalkRingMap` on the image of an element of the stalk of the sheaf of sets. -/
lemma stalkRingMap_ringStalkComparison
    (x : (Ψ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf O)) :
    stalkRingMap g O Φ Ψ e (ringStalkComparison Ψ O x) =
      ringStalkComparison Φ (inverseImageRingSheaf g O) (e.hom.app (Sheaf.ringSheaf O) x) :=
  congrArg
    (fun u ↦ ringStalkComparison Φ (inverseImageRingSheaf g O)
      (e.hom.app (Sheaf.ringSheaf O) u))
    ((Equiv.ofBijective _ (bijective_ringStalkComparison Ψ O)).symm_apply_apply x)

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
  [PreservesFiniteLimits g.inverseImage] in
/-- The map `O_Ψ ⟶ (g⁻¹O)_Φ` is bijective. -/
lemma bijective_stalkRingMap : Function.Bijective (stalkRingMap g O Φ Ψ e) :=
  (bijective_ringStalkComparison Φ (inverseImageRingSheaf g O)).comp
    (((isIso_iff_bijective (e.hom.app (Sheaf.ringSheaf O))).1 inferInstance).comp
      (Equiv.ofBijective _ (bijective_ringStalkComparison Ψ O)).symm.bijective)

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The map `O_Ψ ⟶ (g⁻¹O)_Φ` is additive. -/
lemma stalkRingMap_add (a b : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj) :
    stalkRingMap g O Φ Ψ e (a + b) =
      stalkRingMap g O Φ Ψ e a + stalkRingMap g O Φ Ψ e b := by
  obtain ⟨x, hx⟩ := (bijective_ringStalkComparison Ψ O).2 a
  obtain ⟨y, hy⟩ := (bijective_ringStalkComparison Ψ O).2 b
  subst hx
  subst hy
  rw [← ringStalkComparison_ringAddObj Ψ O x y, stalkRingMap_ringStalkComparison,
    stalkRingMap_ringStalkComparison, stalkRingMap_ringStalkComparison,
    Sheaf.ringAddObj_naturality O e.hom x y, ringCmp_add]

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The map `O_Ψ ⟶ (g⁻¹O)_Φ` is multiplicative. -/
lemma stalkRingMap_mul (a b : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj) :
    stalkRingMap g O Φ Ψ e (a * b) =
      stalkRingMap g O Φ Ψ e a * stalkRingMap g O Φ Ψ e b := by
  obtain ⟨x, hx⟩ := (bijective_ringStalkComparison Ψ O).2 a
  obtain ⟨y, hy⟩ := (bijective_ringStalkComparison Ψ O).2 b
  subst hx
  subst hy
  rw [← ringStalkComparison_ringMulObj Ψ O x y, stalkRingMap_ringStalkComparison,
    stalkRingMap_ringStalkComparison, stalkRingMap_ringStalkComparison,
    Sheaf.ringMulObj_naturality O e.hom x y, ringCmp_mul]

/-- The isomorphism `O_Ψ ≅ (g⁻¹O)_Φ` of rings. -/
def stalkRingEquiv :
    (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj ≃+*
      (Φ.presheafFiber (A := RingCat.{w})).obj (inverseImageRingSheaf g O).obj :=
  { Equiv.ofBijective _ (bijective_stalkRingMap g O Φ Ψ e) with
    map_mul' := stalkRingMap_mul g O Φ Ψ e
    map_add' := stalkRingMap_add g O Φ Ψ e }

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The isomorphism `stalkRingEquiv` is given by `stalkRingMap`. -/
@[simp]
lemma stalkRingEquiv_apply (r : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj) :
    stalkRingEquiv g O Φ Ψ e r = stalkRingMap g O Φ Ψ e r := rfl

section Module

variable (G : SheafOfModules.{w} O)

omit [LocallySmall.{w} D] [J.HasSheafCompose (forget RingCat.{w})] in
/-- The comparison of stalks of `g⁻¹G` at `Φ` is additive for the addition of `G`. -/
private lemma moduleCmp_add
    (m n : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf O G)) :
    moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G)
        (Sheaf.moduleAddObj O G (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)) m n) =
      moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G) m +
        moduleStalkComparison Φ (inverseImageRingSheaf g O)
          ((inverseImageModules g O).obj G) n :=
  (congrArg (moduleStalkComparison Φ (inverseImageRingSheaf g O)
        ((inverseImageModules g O).obj G))
      (moduleAddObj_pullbackModuleObj J g.inverseImage O G
        (Φ.sheafFiber (A := Type w)) m n).symm).trans
    (moduleStalkComparison_moduleAddObj Φ (inverseImageRingSheaf g O)
      ((inverseImageModules g O).obj G) m n)

omit [LocallySmall.{w} D] in
/-- The comparison of stalks of `g⁻¹G` at `Φ` is semilinear for the scalar multiplication of `G`. -/
private lemma moduleCmp_smul
    (r : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf O))
    (m : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf O G)) :
    moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G)
        (Sheaf.moduleSMulObj O G (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)) r m) =
      ringStalkComparison Φ (inverseImageRingSheaf g O) r •
        moduleStalkComparison Φ (inverseImageRingSheaf g O)
          ((inverseImageModules g O).obj G) m :=
  (congrArg (moduleStalkComparison Φ (inverseImageRingSheaf g O)
        ((inverseImageModules g O).obj G))
      (moduleSMulObj_pullbackModuleObj J g.inverseImage O G
        (Φ.sheafFiber (A := Type w)) r m).symm).trans
    (moduleStalkComparison_moduleSMulObj Φ (inverseImageRingSheaf g O)
      ((inverseImageModules g O).obj G) r m)

/-- The map `G_Ψ ⟶ (g⁻¹G)_Φ` that the isomorphism of stalk functors gives. -/
def stalkModuleMap : (DCAG.sheafModuleFiber Ψ O).obj G →
    (DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).obj
      ((inverseImageModules g O).obj G) :=
  fun m ↦ moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G)
    (e.hom.app (Sheaf.moduleSheaf O G)
      ((Equiv.ofBijective _ (bijective_moduleStalkComparison Ψ O G)).symm m))

omit [J.HasSheafCompose (forget RingCat.{w})] [PreservesFiniteLimits g.inverseImage] in
/-- The value of `stalkModuleMap` on the image of an element of the stalk of the sheaf of sets. -/
lemma stalkModuleMap_moduleStalkComparison
    (x : (Ψ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf O G)) :
    stalkModuleMap g O Φ Ψ e G (moduleStalkComparison Ψ O G x) =
      moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G)
        (e.hom.app (Sheaf.moduleSheaf O G) x) :=
  congrArg
    (fun u ↦ moduleStalkComparison Φ (inverseImageRingSheaf g O)
      ((inverseImageModules g O).obj G) (e.hom.app (Sheaf.moduleSheaf O G) u))
    ((Equiv.ofBijective _ (bijective_moduleStalkComparison Ψ O G)).symm_apply_apply x)

omit [J.HasSheafCompose (forget RingCat.{w})] [PreservesFiniteLimits g.inverseImage] in
/-- The map `G_Ψ ⟶ (g⁻¹G)_Φ` is bijective. -/
lemma bijective_stalkModuleMap : Function.Bijective (stalkModuleMap g O Φ Ψ e G) :=
  (bijective_moduleStalkComparison Φ (inverseImageRingSheaf g O)
      ((inverseImageModules g O).obj G)).comp
    (((isIso_iff_bijective (e.hom.app (Sheaf.moduleSheaf O G))).1 inferInstance).comp
      (Equiv.ofBijective _ (bijective_moduleStalkComparison Ψ O G)).symm.bijective)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The map `G_Ψ ⟶ (g⁻¹G)_Φ` is additive. -/
lemma stalkModuleMap_add (a b : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkModuleMap g O Φ Ψ e G (a + b) =
      stalkModuleMap g O Φ Ψ e G a + stalkModuleMap g O Φ Ψ e G b := by
  obtain ⟨x, hx⟩ := (bijective_moduleStalkComparison Ψ O G).2 a
  obtain ⟨y, hy⟩ := (bijective_moduleStalkComparison Ψ O G).2 b
  subst hx
  subst hy
  rw [← moduleStalkComparison_moduleAddObj Ψ O G x y, stalkModuleMap_moduleStalkComparison,
    stalkModuleMap_moduleStalkComparison, stalkModuleMap_moduleStalkComparison,
    Sheaf.moduleAddObj_naturality O G e.hom x y, moduleCmp_add]

/-- The isomorphism `G_Ψ ≅ (g⁻¹G)_Φ` of abelian groups for a sheaf of `O`-modules `G`. -/
@[stacks 05V1 "for sheaves of modules, at a point of a site, for a morphism of topoi whose
stalk functor at the target point is the inverse image followed by the stalk functor at the
source point"]
def stalkAddEquiv :
    (DCAG.sheafModuleFiber Ψ O).obj G ≃+
      (DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).obj
        ((inverseImageModules g O).obj G) :=
  { Equiv.ofBijective _ (bijective_stalkModuleMap g O Φ Ψ e G) with
    map_add' := stalkModuleMap_add g O Φ Ψ e G }

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The isomorphism `stalkAddEquiv` is given by `stalkModuleMap`. -/
@[simp]
lemma stalkAddEquiv_apply (m : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkAddEquiv g O Φ Ψ e G m = stalkModuleMap g O Φ Ψ e G m := rfl

/-- The map `G_Ψ ⟶ (g⁻¹G)_Φ` is semilinear over `O_Ψ ⟶ (g⁻¹O)_Φ`. -/
theorem stalkModuleMap_smul (r : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj)
    (m : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkModuleMap g O Φ Ψ e G (r • m) =
      stalkRingMap g O Φ Ψ e r • stalkModuleMap g O Φ Ψ e G m := by
  obtain ⟨ρ, hρ⟩ := (bijective_ringStalkComparison Ψ O).2 r
  obtain ⟨x, hx⟩ := (bijective_moduleStalkComparison Ψ O G).2 m
  subst hρ
  subst hx
  rw [← moduleStalkComparison_moduleSMulObj Ψ O G ρ x, stalkModuleMap_moduleStalkComparison,
    stalkModuleMap_moduleStalkComparison, stalkRingMap_ringStalkComparison,
    Sheaf.moduleSMulObj_naturality O G e.hom ρ x, moduleCmp_smul]

/-- The isomorphism `G_Ψ ≅ (g⁻¹G)_Φ` is semilinear over `O_Ψ ≅ (g⁻¹O)_Φ`. -/
@[stacks 05V1 "semilinearity of the comparison, for sheaves of modules"]
theorem stalkAddEquiv_smul (r : (Ψ.presheafFiber (A := RingCat.{w})).obj O.obj)
    (m : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkAddEquiv g O Φ Ψ e G (r • m) =
      stalkRingEquiv g O Φ Ψ e r • stalkAddEquiv g O Φ Ψ e G m :=
  stalkModuleMap_smul g O Φ Ψ e G r m

end Module

section Naturality

variable {G G' : SheafOfModules.{w} O} (α : G ⟶ G')

omit [LocallySmall.{w} D] [J.HasSheafCompose (forget RingCat.{w})]
  [PreservesFiniteLimits g.inverseImage] in
/-- The comparison of stalks of `g⁻¹G` at `Φ` is natural in `G`. -/
private lemma moduleCmp_naturality
    (m : (g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf O G)) :
    moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G')
        ((g.inverseImage ⋙ Φ.sheafFiber (A := Type w)).map
          ((Sheaf.moduleSheafFunctor O).map α) m) =
      (DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).map
        ((inverseImageModules g O).map α)
        (moduleStalkComparison Φ (inverseImageRingSheaf g O)
          ((inverseImageModules g O).obj G) m) :=
  moduleStalkComparison_naturality Φ (inverseImageRingSheaf g O)
    ((inverseImageModules g O).map α) m

omit [J.HasSheafCompose (forget RingCat.{w})] [PreservesFiniteLimits g.inverseImage] in
/-- The map `G_Ψ ⟶ (g⁻¹G)_Φ` is natural in `G`. -/
theorem stalkModuleMap_naturality (m : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkModuleMap g O Φ Ψ e G' ((DCAG.sheafModuleFiber Ψ O).map α m) =
      (DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).map
        ((inverseImageModules g O).map α) (stalkModuleMap g O Φ Ψ e G m) := by
  obtain ⟨x, hx⟩ := (bijective_moduleStalkComparison Ψ O G).2 m
  subst hx
  rw [← moduleStalkComparison_naturality Ψ O α x, stalkModuleMap_moduleStalkComparison,
    stalkModuleMap_moduleStalkComparison, ← moduleCmp_naturality g O Φ α]
  refine congrArg
    (moduleStalkComparison Φ (inverseImageRingSheaf g O) ((inverseImageModules g O).obj G')) ?_
  rw [← types_comp_apply ((Ψ.sheafFiber (A := Type w)).map
      ((Sheaf.moduleSheafFunctor O).map α)) (e.hom.app (Sheaf.moduleSheaf O G')),
    e.hom.naturality, types_comp_apply]

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The isomorphism `G_Ψ ≅ (g⁻¹G)_Φ` is natural in `G`. -/
theorem stalkAddEquiv_naturality (m : (DCAG.sheafModuleFiber Ψ O).obj G) :
    stalkAddEquiv g O Φ Ψ e G' ((DCAG.sheafModuleFiber Ψ O).map α m) =
      (DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).map
        ((inverseImageModules g O).map α) (stalkAddEquiv g O Φ Ψ e G m) :=
  stalkModuleMap_naturality g O Φ Ψ e α m

end Naturality

section NatIso

/-- The isomorphism `G_Ψ ≅ (g⁻¹G)_Φ` of `O_Ψ`-modules, where `O_Ψ` acts on the target through `O_Ψ ≅
(g⁻¹O)_Φ`. -/
def stalkLinearEquiv (G : SheafOfModules.{w} O) :
    (DCAG.sheafModuleFiber Ψ O).obj G ≃ₗ[(Ψ.presheafFiber (A := RingCat.{w})).obj O.obj]
      (ModuleCat.restrictScalars (stalkRingEquiv g O Φ Ψ e).toRingHom).obj
        ((DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O)).obj
          ((inverseImageModules g O).obj G)) :=
  { stalkAddEquiv g O Φ Ψ e G with
    map_smul' := stalkAddEquiv_smul g O Φ Ψ e G }

/-- The stalk functor at `Ψ` on sheaves of `O`-modules is the inverse image along `g`, followed by
the stalk functor at `Φ` and the restriction of scalars along `O_Ψ ≅ (g⁻¹O)_Φ`. -/
@[stacks 05V1 "for sheaves of modules, as a natural isomorphism of stalk functors"]
def stalkNatIso :
    DCAG.sheafModuleFiber Ψ O ≅
      inverseImageModules g O ⋙ DCAG.sheafModuleFiber Φ (inverseImageRingSheaf g O) ⋙
        ModuleCat.restrictScalars (stalkRingEquiv g O Φ Ψ e).toRingHom :=
  NatIso.ofComponents (fun G ↦ (stalkLinearEquiv g O Φ Ψ e G).toModuleIso)
    (fun α ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
      stalkAddEquiv_naturality g O Φ Ψ e α m))

end NatIso

end DCAG.Sheaves.StalkInverseImage

end
