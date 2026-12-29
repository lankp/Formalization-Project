/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem

/-!
# Global functions of an algebraic space: the base algebra, and the componentwise splitting

The global regular functions of a presheaf `F` on the big fppf site of `S` are the compatible
families of functions on its étale charts, that is the sections of the structure presheaf of
the small étale site.  Two structures on them are built here, both of them ingredients of
Tag 0DMY.

First, when the base is the spectrum of a ring `A` they form an `A`-algebra: a scalar `a` is
sent to the family of its pullbacks along the structure morphisms of the charts, which is a
compatible family because every morphism of charts is a morphism over the base.

Second, once the points of `F` carry a topology, the global functions map to the product,
over the connected components of the point space, of the functions on those charts whose
whole image lies in one component.  When each component is open — so that each chart splits
as a disjoint union of the parts lying over each component — this map is a bijection, and the
product decomposition of Tag 0DMY follows from it.

## Main definitions

* `AlgebraicGeometry.Space.globalFunctions` is the ring of global regular functions, the
  sections of the structure presheaf of the small étale site.
* `AlgebraicGeometry.Space.baseToGlobalFunctions` is the canonical ring homomorphism from the
  base ring to the global functions, and
  `AlgebraicGeometry.Space.globalFunctionsAlgebra` the algebra structure it induces.
* `AlgebraicGeometry.Space.sectionSupport` is the set of points at which a global function
  does not vanish.

## Main results

* `AlgebraicGeometry.Space.mem_sectionSupport_iff`: the support of a global function, the set
  of points where it does not vanish, is detected on any one chart through that point.

## Implementation notes

The ring structure is `RingCat.sectionsSubring` transported to the commutative setting, as
there is no unconditional `CommRing` instance on the sections of a functor into
`CommRingCat`: Mathlib's `CommRingCat.limitCommRing` is stated only under a smallness
hypothesis on the sections, which fails here because the small étale site of a `Scheme.{u}`
lives in `Type (u + 1)`.

`AlgebraicGeometry.Space.baseToGlobalFunctions` has the same body as
`AlgebraicGeometry.Space.baseRingHom`, but not the same type, and neither subsumes the other.
`baseRingHom` lands in `DCAG.Cohomology.SiteModules.GlobalSectionRing` of the ring sheaf of
the small étale *ringed* site, so it takes the algebraicity hypothesis on `F` that building
that ringed site needs; the global functions themselves need no such hypothesis, and the
algebra structure is wanted on them for an arbitrary presheaf.  The two carriers are the same
subring of `∀ U, Γ(U, 𝒪_U)` whenever both are defined, so the homomorphisms agree, but
stating that needs the ringed site in scope and is therefore not done here.

The topology on the points is an instance argument of everything that mentions connected
components, rather than a fixed choice.  The results that genuinely need the topology of
Tag 03BX are confined to the sections where `AlgebraicGeometry.Space.pointTopology` — the
constructive one, which needs no algebraicity hypothesis — is a local instance.  So the
decomposition applies to any topology on the points for which the components are open.

## References

* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 0DMY](https://stacks.math.columbia.edu/tag/0DMY)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- For an idempotent global function `e`, the basic open of `1 - e` is the complement of the
basic open of `e`. -/
theorem mem_basicOpen_one_sub_of_isIdempotentElem (Y : Scheme.{u}) (e : Γ(Y, ⊤))
    (he : IsIdempotentElem e) (x : Y) :
    x ∈ Y.basicOpen (1 - e) ↔ x ∉ Y.basicOpen e := by
  rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top, map_sub, map_one]
  rcases IsLocalRing.isIdempotentElem_eq_zero_or_one
    (he.map (Y.presheaf.germ ⊤ x trivial).hom) with h | h <;> simp [h]

/-- An idempotent global function with full basic open is `1`, and one with empty basic open
is `0`. -/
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
        fun h1 => h x ((Y.mem_basicOpen_top e x).mpr (h1 ▸ isUnit_one))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Space

section Presheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The ring of global regular functions of a presheaf on the big fppf site of `S`: the
compatible families of regular functions on its étale charts. -/
abbrev globalFunctions : Type (u + 1) :=
  (structurePresheaf B S hS F ⋙ forget CommRingCat).sections

/-- Pointwise ring operations on compatible families of regular functions. -/
noncomputable instance globalFunctionsCommRing : CommRing (globalFunctions B S hS F) :=
  @Subring.toCommRing
    (∀ U, (structurePresheaf B S hS F).obj U) _
    (RingCat.sectionsSubring
      (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat))

end Presheaf

section Base

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)

/-- The canonical ring homomorphism from the base ring to the global regular functions of a
presheaf over `Spec A`: a scalar is sent to the family of its pullbacks along the structure
morphisms of the étale charts. -/
noncomputable def baseToGlobalFunctions :
    A →+* globalFunctions B (Spec (.of A)) hA X where
  toFun a := ⟨fun U =>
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
  map_one' := Subtype.ext <| funext fun _ => RingHom.map_one _
  map_mul' a b := Subtype.ext <| funext fun _ => RingHom.map_mul _ a b
  map_zero' := Subtype.ext <| funext fun _ => RingHom.map_zero _
  map_add' a b := Subtype.ext <| funext fun _ => RingHom.map_add _ a b

/-- The canonical algebra structure on the global regular functions of a presheaf over
`Spec A`. -/
noncomputable instance globalFunctionsAlgebra :
    Algebra A (globalFunctions B (Spec (.of A)) hA X) :=
  (baseToGlobalFunctions A B hA X).toAlgebra

end Base

/-! ### Restricting an étale chart to an open subscheme of its source -/

section Charts

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A morphism of étale charts does not move the point of the presheaf that a point of the
source chart represents. -/
theorem pointsMap_chart_hom {U W : SmallEtale B S hS F} (g : W ⟶ U)
    (p : points B S hS (yoneda.obj W.obj.left)) :
    pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom
        (pointsMap B S hS (yoneda.obj W.obj.left) (yoneda.map g.hom.left) p) =
      pointsMap B S hS (yoneda.obj W.obj.left) W.obj.hom p := by
  have h : yoneda.map g.hom.left ≫ U.obj.hom = W.obj.hom := by simp
  rw [← h, pointsMap_comp]
  rfl

/-- Two points of two étale charts of `F` representing the same point of `F` are the images
of a single point of a common chart. -/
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

/-- Whether a point of a chart lies in the basic open of a global function does not depend on
the chart it is read on. -/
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
    (fun W : ((BigFppfOver.toScheme B S hS).obj V.obj.left).Opens =>
      pointsToScheme B S hS V.obj.left p ∈ W)
    (Scheme.preimage_basicOpen_top ((BigFppfOver.toScheme B S hS).map g.hom.left) r))

/-- The *support* of a global function: the points of `F` at which it does not vanish, read
on any étale chart. -/
def sectionSupport (s : globalFunctions B S hS F) : Set (points B S hS F) :=
  {x | ∃ (U : SmallEtale B S hS F) (p : points B S hS (yoneda.obj U.obj.left)),
    pointsToScheme B S hS U.obj.left p ∈
        ((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U)) ∧
      pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p = x}

/-- The value of an idempotent global function on a chart is idempotent. -/
private theorem isIdempotentElem_val (s : globalFunctions B S hS F) (hs : IsIdempotentElem s)
    (U : SmallEtale B S hS F) : IsIdempotentElem (s.val (op U)) :=
  congrArg (fun t : globalFunctions B S hS F => t.val (op U)) hs.eq

/-- The support of a global function is detected on any single chart. -/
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
  · exact fun hp => ⟨U, p, hp, rfl⟩

end Charts

/-! ### Restriction of global functions to the charts of a connected component -/

section Components

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) [TopologicalSpace (points B S hS F)]

/-- The set of points belonging to a connected component of the point space.  For any
representative `x` of `c` this is `connectedComponent x`. -/
def connectedComponentCarrier (c : ConnectedComponents (points B S hS F)) :
    Set (points B S hS F) :=
  ConnectedComponents.mk ⁻¹' {c}

/-- A connected component of the point space is a connected subset. -/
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

/-- Every point of an algebraic space comes from a point of one of its étale charts. -/
theorem exists_chart_point (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    ∃ (U : SmallEtale B S hS F) (p : points B S hS (yoneda.obj U.obj.left)),
      pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom p = x := by
  obtain ⟨U, f, hs, he⟩ := hF.exists_atlas
  obtain ⟨p, hp⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp hs x
  exact ⟨⟨CostructuredArrow.mk f, he⟩, p, hp⟩

/-- The support of a global function is open. -/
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
  refine isOpen_iUnion fun U =>
    isOpenMap_pointsMap_of_presheafEtale B S hS U.obj.hom U.property _ ?_
  exact (isOpen_yoneda_iff_isSchemeOpen B S hS U.obj.left _).mpr
    ⟨_, (((BigFppfOver.toScheme B S hS).obj U.obj.left).basicOpen (s.val (op U))).isOpen,
      fun _ => Iff.rfl⟩

/-- The support of an *idempotent* global function is clopen. -/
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
