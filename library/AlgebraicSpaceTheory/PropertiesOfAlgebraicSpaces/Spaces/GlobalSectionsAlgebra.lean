/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem

/-!
# Global functions of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.globalFunctions`: the ring of global functions of a presheaf over `S`:
  the compatible families of regular functions on its étale charts.
* `AlgebraicGeometry.Space.baseToGlobalFunctions`: the homomorphism from `A` to the global functions
  of a presheaf over `Spec A`.
* `AlgebraicGeometry.Space.sectionSupport`: the points of `F` at which a global function does not
  vanish.
* `AlgebraicGeometry.Space.connectedComponentCarrier`: the points of a connected component of `F`.

## Main results

* `AlgebraicGeometry.Scheme.mem_basicOpen_one_sub_of_isIdempotentElem`: for an idempotent `e`, the
  basic open of `1 - e` is the complement of that of `e`.
* `AlgebraicGeometry.Scheme.isIdempotentElem_eq_of_basicOpen`: an idempotent global function is `1`
  if its basic open is everything and `0` if it is empty.
* `AlgebraicGeometry.Space.globalFunctionsCommRing`: the ring structure of the global functions.
* `AlgebraicGeometry.Space.globalFunctionsAlgebra`: the global functions of a presheaf over `Spec A`
  are an `A`-algebra.
* `AlgebraicGeometry.Space.exists_common_chart`: two points of étale charts with the same image in
  `F` come from a point of a common chart.
* `AlgebraicGeometry.Space.basicOpen_section_map`: the basic open of a global function is compatible
  with morphisms of charts.
* `AlgebraicGeometry.Space.mem_sectionSupport_iff`: a global function vanishes at a point if and
  only if it does so on any chart.
* `AlgebraicGeometry.Space.isConnected_connectedComponentCarrier`: a connected component is
  connected.
* `AlgebraicGeometry.Space.exists_chart_point`: every point of an algebraic space comes from a point
  of an étale chart.
* `AlgebraicGeometry.Space.isOpen_sectionSupport`: the set of points at which a global function does
  not vanish is open.
* `AlgebraicGeometry.Space.isClopen_sectionSupport`: the set of points at which an idempotent global
  function does not vanish is open and closed.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- For an idempotent `e`, the basic open of `1 - e` is the complement of that of `e`. -/
theorem mem_basicOpen_one_sub_of_isIdempotentElem (Y : Scheme.{u}) (e : Γ(Y, ⊤))
    (he : IsIdempotentElem e) (x : Y) :
    x ∈ Y.basicOpen (1 - e) ↔ x ∉ Y.basicOpen e := by
  rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top, map_sub, map_one]
  rcases IsLocalRing.isIdempotentElem_eq_zero_or_one
    (he.map (Y.presheaf.germ ⊤ x trivial).hom) with h | h <;> simp [h]

/-- An idempotent global function is `1` if its basic open is everything and `0` if it is empty. -/
theorem isIdempotentElem_eq_of_basicOpen (Y : Scheme.{u}) (e : Γ(Y, ⊤))
    (he : IsIdempotentElem e) :
    ((∀ x : Y, x ∈ Y.basicOpen e) → e = 1) ∧ ((∀ x : Y, x ∉ Y.basicOpen e) → e = 0) := by
  constructor
  · intro h
    apply TopCat.Presheaf.section_ext ⟨Y.presheaf, Y.sheaf.2⟩
    intro x hx
    rw [map_one]
    exact (IsIdempotentElem.iff_eq_one_of_isUnit
      ((Y.mem_basicOpen_top e x).mp (h x))).mp
      (he.map (Y.presheaf.germ ⊤ x hx).hom)
  · intro h
    apply TopCat.Presheaf.section_ext ⟨Y.presheaf, Y.sheaf.2⟩
    intro x hx
    rw [map_zero]
    exact (IsLocalRing.isIdempotentElem_eq_zero_or_one
      (he.map (Y.presheaf.germ ⊤ x hx).hom)).resolve_right
        fun h1 ↦ h x ((Y.mem_basicOpen_top e x).mpr (h1 ▸ isUnit_one))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Space

section Presheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The ring of global functions of a presheaf over `S`: the compatible families of regular
functions on its étale charts. -/
abbrev globalFunctions : Type (u + 1) :=
  (structurePresheaf B S hS F ⋙ forget CommRingCat).sections

/-- The ring structure of the global functions. -/
noncomputable instance globalFunctionsCommRing : CommRing (globalFunctions B S hS F) :=
  @Subring.toCommRing
    (∀ U, (structurePresheaf B S hS F).obj U) _
    (RingCat.sectionsSubring
      (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat))

end Presheaf

section Base

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)

/-- The homomorphism from `A` to the global functions of a presheaf over `Spec A`. -/
noncomputable def baseToGlobalFunctions :
    A →+* globalFunctions B (Spec (.of A)) hA X where
  toFun a := ⟨fun U ↦
    (((Scheme.ΓSpecIso (.of A)).inv ≫
      Scheme.Γ.map ((B.inclusion.map
        ((SmallEtale.toOver B (Spec (.of A)) hA X).obj U.unop).hom).op)).hom a),
    by
      intro U V g
      let T := SmallEtale.toOver B (Spec (.of A)) hA X
      have hw :
          B.inclusion.map (T.map g.unop).left ≫
              B.inclusion.map (T.obj U.unop).hom =
            B.inclusion.map (T.obj V.unop).hom := by
        simpa only [← Functor.map_comp] using
          congrArg B.inclusion.map (Over.w (T.map g.unop))
      change (((Scheme.ΓSpecIso (.of A)).inv ≫
        (B.inclusion.map (T.obj U.unop).hom).appTop ≫
        (B.inclusion.map (T.map g.unop).left).appTop).hom a) =
        (((Scheme.ΓSpecIso (.of A)).inv ≫
          (B.inclusion.map (T.obj V.unop).hom).appTop).hom a)
      rw [← Scheme.Hom.comp_appTop, hw]⟩
  map_one' := Subtype.ext <| funext fun _ ↦ RingHom.map_one _
  map_mul' a b := Subtype.ext <| funext fun _ ↦ RingHom.map_mul _ a b
  map_zero' := Subtype.ext <| funext fun _ ↦ RingHom.map_zero _
  map_add' a b := Subtype.ext <| funext fun _ ↦ RingHom.map_add _ a b

/-- The global functions of a presheaf over `Spec A` are an `A`-algebra. -/
noncomputable instance globalFunctionsAlgebra :
    Algebra A (globalFunctions B (Spec (.of A)) hA X) :=
  (baseToGlobalFunctions A B hA X).toAlgebra

end Base

/-! ### Restricting an étale chart to an open subscheme of its source -/

section Charts

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A morphism of étale charts is compatible with the maps to the points of `F`. -/
theorem pointsMap_chart_hom {U W : SmallEtale B S hS F} (g : W ⟶ U)
    (p : points B S hS (yoneda.obj W.obj.left)) :
    pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom
        (pointsMap B S hS (yoneda.obj W.obj.left) (yoneda.map g.hom.left) p) =
      pointsMap B S hS (yoneda.obj W.obj.left) W.obj.hom p := by
  have h : yoneda.map g.hom.left ≫ U.obj.hom = W.obj.hom := by simp
  rw [← h, pointsMap_comp, Function.comp_apply]

/-- Two points of étale charts with the same image in `F` come from a point of a common chart. -/
theorem exists_common_chart (U V : SmallEtale B S hS F)
    (p : points B S hS (yoneda.obj U.obj.left))
    (q : points B S hS (yoneda.obj V.obj.left))
    (hpq : pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p =
      pointsMap B S hS (yoneda.obj V.obj.left) V.obj.hom q) :
    ∃ (W : SmallEtale B S hS F) (a : W ⟶ U) (b : W ⟶ V)
      (r : points B S hS (yoneda.obj W.obj.left)),
      pointsMap B S hS (yoneda.obj W.obj.left) (yoneda.map a.hom.left) r = p ∧
      pointsMap B S hS (yoneda.obj W.obj.left) (yoneda.map b.hom.left) r = q := by
  have sq : IsPullback (yoneda.map (U.property.rep.fst' V.obj.hom))
      (yoneda.map (U.property.rep.snd V.obj.hom)) U.obj.hom V.obj.hom :=
    U.property.rep.isPullback' V.obj.hom
  have hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (U.property.rep.snd V.obj.hom) :=
    U.property.property V.obj.hom _ _ sq
  refine ⟨⟨CostructuredArrow.mk (yoneda.map (U.property.rep.snd V.obj.hom) ≫ V.obj.hom),
      etale_comp_of_scheme B S hS _ V.obj.hom hb V.property⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk (U.property.rep.fst' V.obj.hom) sq.w),
    ObjectProperty.homMk (CostructuredArrow.homMk (U.property.rep.snd V.obj.hom) rfl), ?_⟩
  exact exists_points_of_isPullback B S hS sq p q hpq

/-- The basic open of a global function is compatible with morphisms of charts. -/
theorem basicOpen_section_map (s : globalFunctions B S hS F)
    {U V : SmallEtale B S hS F} (g : V ⟶ U)
    (p : points B S hS (yoneda.obj V.obj.left)) :
    pointsToScheme B S hS U.obj.left
          (pointsMap B S hS (yoneda.obj V.obj.left) (yoneda.map g.hom.left) p) ∈
        ((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U)) ↔
      pointsToScheme B S hS V.obj.left p ∈
        ((BigFppfOver.toScheme B S hS).obj V.obj.left).basicOpen (s.val (op V)) := by
  rw [pointsToScheme_pointsMap_yoneda]
  obtain ⟨r, hr⟩ : ∃ r : Γ((BigFppfOver.toScheme B S hS).obj U.obj.left, ⊤),
      r = s.val (op U) := ⟨s.val (op U), rfl⟩
  have hs : ((BigFppfOver.toScheme B S hS).map g.hom.left).appTop r = s.val (op V) := by
    rw [hr]; exact s.property g.op
  rw [← hr, ← hs]
  exact Iff.of_eq (congrArg
    (fun W : ((BigFppfOver.toScheme B S hS).obj V.obj.left).Opens ↦
      pointsToScheme B S hS V.obj.left p ∈ W)
    (Scheme.preimage_basicOpen_top ((BigFppfOver.toScheme B S hS).map g.hom.left) r))

/-- The points of `F` at which a global function does not vanish. -/
def sectionSupport (s : globalFunctions B S hS F) : Set (points B S hS F) :=
  {x | ∃ (U : SmallEtale B S hS F) (p : points B S hS (yoneda.obj U.obj.left)),
    pointsToScheme B S hS U.obj.left p ∈
        ((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U)) ∧
      pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p = x}

/-- The values of an idempotent global function on charts are idempotent. -/
private theorem isIdempotentElem_val (s : globalFunctions B S hS F) (hs : IsIdempotentElem s)
    (U : SmallEtale B S hS F) : IsIdempotentElem (s.val (op U)) :=
  congrArg (fun t : globalFunctions B S hS F ↦ t.val (op U)) hs.eq

/-- A global function vanishes at a point if and only if it does so on any chart. -/
theorem mem_sectionSupport_iff (s : globalFunctions B S hS F) (U : SmallEtale B S hS F)
    (p : points B S hS (yoneda.obj U.obj.left)) :
    pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p ∈ sectionSupport B S hS F s ↔
      pointsToScheme B S hS U.obj.left p ∈
        ((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U)) := by
  constructor
  · rintro ⟨V, q, hq, he⟩
    obtain ⟨W, a, b, r, hr, hr'⟩ := exists_common_chart B S hS F U V p q he.symm
    rw [← hr]
    exact (basicOpen_section_map B S hS F s a r).mpr
      ((basicOpen_section_map B S hS F s b r).mp (hr' ▸ hq))
  · exact fun hp ↦ ⟨U, p, hp, rfl⟩

end Charts

/-! ### Restriction of global functions to the charts of a connected component -/

section Components

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) [TopologicalSpace (points B S hS F)]

/-- The points of a connected component of `F`. -/
def connectedComponentCarrier (c : ConnectedComponents (points B S hS F)) :
    Set (points B S hS F) :=
  ConnectedComponents.mk ⁻¹' {c}

/-- A connected component is connected. -/
theorem isConnected_connectedComponentCarrier (c : ConnectedComponents (points B S hS F)) :
    IsConnected (connectedComponentCarrier B S hS F c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

end Components

/-! ### The point topology enters -/

section PointTopology

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Every point of an algebraic space comes from a point of an étale chart. -/
theorem exists_chart_point (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    ∃ (U : SmallEtale B S hS F) (p : points B S hS (yoneda.obj U.obj.left)),
      pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p = x := by
  obtain ⟨U, f, hs, he⟩ := hF.exists_atlas
  obtain ⟨p, hp⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp hs x
  exact ⟨⟨CostructuredArrow.mk f, he⟩, p, hp⟩

/-- The set of points at which a global function does not vanish is open. -/
theorem isOpen_sectionSupport (s : globalFunctions B S hS F) :
    IsOpen (sectionSupport B S hS F s) := by
  have he : sectionSupport B S hS F s =
      ⋃ U : SmallEtale B S hS F,
        pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom ''
          (pointsToScheme B S hS U.obj.left ⁻¹'
            (((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen
              (s.val (op U)) : Set _)) := by
    ext x
    simp only [sectionSupport, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      Set.mem_preimage]
    rfl
  rw [he]
  refine isOpen_iUnion fun U ↦
    isOpenMap_pointsMap_of_presheafEtale B S hS U.obj.hom U.property _ ?_
  exact (isOpen_yoneda_iff_isSchemeOpen B S hS U.obj.left _).mpr
    ⟨_, (((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U))).isOpen,
      fun _ ↦ Iff.rfl⟩

/-- The set of points at which an idempotent global function does not vanish is open and closed. -/
theorem isClopen_sectionSupport (hF : IsAlgebraicSpace B S hS F)
    (s : globalFunctions B S hS F) (hs : IsIdempotentElem s) :
    IsClopen (sectionSupport B S hS F s) := by
  have hc : (sectionSupport B S hS F s)ᶜ = sectionSupport B S hS F (1 - s) := by
    ext x
    obtain ⟨U, p, rfl⟩ := exists_chart_point B S hS F hF x
    rw [Set.mem_compl_iff, mem_sectionSupport_iff, mem_sectionSupport_iff]
    exact (Scheme.mem_basicOpen_one_sub_of_isIdempotentElem _ _
      (isIdempotentElem_val B S hS F s hs U) _).symm
  exact ⟨isOpen_compl_iff.mp (hc ▸ isOpen_sectionSupport B S hS F (1 - s)),
    isOpen_sectionSupport B S hS F s⟩

end PointTopology

end AlgebraicGeometry.Space

end
