/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact

/-!
# Composition with an étale morphism is left adjoint to base change

Let $f : X → Y$ be an étale representable morphism of algebraic spaces over $S$. The functor $U ↦ U$
from étale charts of $X$ to étale charts of $Y$ is left adjoint to base change $V ↦ V ×_Y X$. So
restriction of modules to $X$ is left adjoint to the functor $ℱ ↦ (V ↦ ℱ(V ×_Y X))$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtalePostcompBaseChangeAdjunction`: the adjunction on étale charts.
* `AlgebraicGeometry.Space.etaleModulePullbackSmallBaseChangeAdjunction`: the adjunction on modules.

## Main results

* `AlgebraicGeometry.Space.smallEtalePostcompBaseChangeAdjunction_counit_left`: the counit is the
  projection $V ×_Y X → V$.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-! ### Morphisms of charts -/

/-- The morphism of schemes of a morphism `k` over $Y$ from a chart `c` of $X$ to a chart `V` of
$Y$. -/
def postcompLeft (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) : c.1.left ⟶ V.1.left := k.hom.left

/-- The morphism of schemes of a composite is the composite of the morphisms of schemes. -/
theorem postcompLeft_comp (c : SmallEtale B S hS X.1) {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) (l : V ⟶ V') :
    postcompLeft B S hS f hf c V' (k ≫ l) =
      postcompLeft B S hS f hf c V k ≫ l.hom.left := rfl

/-- The morphism of schemes of a morphism over $Y$ from `c` to `V` is a morphism over $Y$. -/
theorem yoneda_postcompLeft (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) :
    yoneda.map (postcompLeft B S hS f hf c V k) ≫ V.1.hom = c.1.hom ≫ f.hom :=
  CostructuredArrow.w k.hom

/-- A morphism of charts over $Y$ is determined by its morphism of schemes. -/
theorem postcompLeft_injective (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    {k k' : (smallEtalePostcomp B S hS f hf).obj c ⟶ V}
    (h : postcompLeft B S hS f hf c V k = postcompLeft B S hS f hf c V k') : k = k' :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h)

variable (hrep : yoneda.relativelyRepresentable f.hom)

/-- The morphism of schemes of a morphism over $X$ from a chart `c` of $X$ to $V ×_Y X$. -/
noncomputable def baseChangeLeft (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) :
    c.1.left ⟶ hrep.pullback V.1.hom := m.hom.left

/-- The morphism of schemes of a morphism from `c` to $V ×_Y X$ is a morphism over $X$. -/
theorem yoneda_baseChangeLeft (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) :
    yoneda.map (baseChangeLeft B S hS f hrep c V m) ≫ hrep.fst V.1.hom = c.1.hom :=
  CostructuredArrow.w m.hom

/-- A morphism of charts to $V ×_Y X$ is determined by its morphism of schemes. -/
theorem baseChangeLeft_injective (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    {m m' : c ⟶ (smallBaseChange B S hS f hrep).obj V}
    (h : baseChangeLeft B S hS f hrep c V m = baseChangeLeft B S hS f hrep c V m') : m = m' :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h)

/-- The morphism of schemes $V ×_Y X → V' ×_Y X$ of a morphism `l` of charts of $Y$. -/
noncomputable def baseChangeMapLeft {V V' : SmallEtale B S hS Y.1} (l : V ⟶ V') :
    hrep.pullback V.1.hom ⟶ hrep.pullback V'.1.hom :=
  ((smallBaseChange B S hS f hrep).map l).hom.left

/-- The base change of a morphism of charts is a morphism over $X$. -/
theorem yoneda_baseChangeMapLeft_comp_fst {V V' : SmallEtale B S hS Y.1} (l : V ⟶ V') :
    yoneda.map (baseChangeMapLeft B S hS f hrep l) ≫ hrep.fst V'.1.hom = hrep.fst V.1.hom :=
  hrep.lift_fst _ _ _

/-- The base change of a morphism of charts is compatible with the projections to $V$ and $V'$. -/
theorem baseChangeMapLeft_comp_snd {V V' : SmallEtale B S hS Y.1} (l : V ⟶ V') :
    baseChangeMapLeft B S hS f hrep l ≫ hrep.snd V'.1.hom =
      hrep.snd V.1.hom ≫ l.hom.left :=
  hrep.lift_snd _ _ _

/-- The morphism of schemes of a composite with a base change is the composite of the morphisms of
schemes. -/
theorem baseChangeLeft_comp (c : SmallEtale B S hS X.1) {V V' : SmallEtale B S hS Y.1}
    (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) (l : V ⟶ V') :
    baseChangeLeft B S hS f hrep c V' (m ≫ (smallBaseChange B S hS f hrep).map l) =
      baseChangeLeft B S hS f hrep c V m ≫ baseChangeMapLeft B S hS f hrep l := rfl

/-! ### The bijection of morphisms -/

/-- A morphism over $Y$ from a chart `c` of $X$ to `V` gives a morphism over $X$ from `c` to $V ×_Y
X$. -/
noncomputable def postcompToBaseChange (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) :
    c ⟶ (smallBaseChange B S hS f hrep).obj V :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hrep.lift c.1.hom (postcompLeft B S hS f hf c V k)
      (yoneda_postcompLeft B S hS f hf c V k).symm)
    (hrep.lift_fst _ _ _))

/-- The underlying map of `AlgebraicGeometry.Space.postcompToBaseChange` is the map into the fibre
product given by its two components. -/
theorem baseChangeLeft_postcompToBaseChange (c : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1) (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) :
    baseChangeLeft B S hS f hrep c V (postcompToBaseChange B S hS f hf hrep c V k) =
      hrep.lift c.1.hom (postcompLeft B S hS f hf c V k)
        (yoneda_postcompLeft B S hS f hf c V k).symm := rfl

/-- A morphism over $X$ from `c` to $V ×_Y X$ gives a morphism over $Y$ from `c` to `V`, the
composite with the projection. -/
noncomputable def baseChangeToPostcomp (c : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) :
    (smallEtalePostcomp B S hS f hf).obj c ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (baseChangeLeft B S hS f hrep c V m ≫ hrep.snd V.1.hom)
    (by
      change yoneda.map (baseChangeLeft B S hS f hrep c V m ≫ hrep.snd V.1.hom) ≫ V.1.hom
        = c.1.hom ≫ f.hom
      rw [Functor.map_comp, Category.assoc, ← hrep.w, ← Category.assoc,
        yoneda_baseChangeLeft]))

/-- The morphism of schemes of the morphism over $Y$ given by `m` is the composite of `m` and the
projection. -/
theorem postcompLeft_baseChangeToPostcomp (c : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1) (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) :
    postcompLeft B S hS f hf c V (baseChangeToPostcomp B S hS f hf hrep c V m) =
      baseChangeLeft B S hS f hrep c V m ≫ hrep.snd V.1.hom := rfl

/-- A morphism over $Y$ is the one given by its morphism to $V ×_Y X$. -/
theorem baseChangeToPostcomp_postcompToBaseChange (c : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1) (k : (smallEtalePostcomp B S hS f hf).obj c ⟶ V) :
    baseChangeToPostcomp B S hS f hf hrep c V
        (postcompToBaseChange B S hS f hf hrep c V k) = k := by
  refine postcompLeft_injective B S hS f hf c V ?_
  rw [postcompLeft_baseChangeToPostcomp, baseChangeLeft_postcompToBaseChange, hrep.lift_snd]

/-- A morphism to $V ×_Y X$ is the one given by its morphism over $Y$. -/
theorem postcompToBaseChange_baseChangeToPostcomp (c : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1) (m : c ⟶ (smallBaseChange B S hS f hrep).obj V) :
    postcompToBaseChange B S hS f hf hrep c V
        (baseChangeToPostcomp B S hS f hf hrep c V m) = m := by
  refine baseChangeLeft_injective B S hS f hrep c V ?_
  rw [baseChangeLeft_postcompToBaseChange]
  refine hrep.hom_ext ?_ ?_
  · rw [hrep.lift_fst, yoneda_baseChangeLeft]
  · rw [hrep.lift_snd, postcompLeft_baseChangeToPostcomp]

/-- For an étale representable morphism $f : X → Y$, the functor from étale charts of $X$ to étale
charts of $Y$ that composes with $f$ is left adjoint to base change. -/
noncomputable def smallEtalePostcompBaseChangeAdjunction :
    smallEtalePostcomp B S hS f hf ⊣ smallBaseChange B S hS f hrep :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c V ↦
        { toFun := postcompToBaseChange B S hS f hf hrep c V
          invFun := baseChangeToPostcomp B S hS f hf hrep c V
          left_inv := baseChangeToPostcomp_postcompToBaseChange B S hS f hf hrep c V
          right_inv := postcompToBaseChange_baseChangeToPostcomp B S hS f hf hrep c V }
      homEquiv_naturality_left_symm := by
        intro c' c V g m
        refine postcompLeft_injective B S hS f hf c' V ?_
        change baseChangeLeft B S hS f hrep c' V (g ≫ m) ≫ hrep.snd V.1.hom
          = g.hom.left ≫ baseChangeLeft B S hS f hrep c V m ≫ hrep.snd V.1.hom
        exact Category.assoc _ _ _
      homEquiv_naturality_right := by
        intro c V V' k l
        refine baseChangeLeft_injective B S hS f hrep c V' ?_
        change baseChangeLeft B S hS f hrep c V'
            (postcompToBaseChange B S hS f hf hrep c V' (k ≫ l))
          = baseChangeLeft B S hS f hrep c V'
              (postcompToBaseChange B S hS f hf hrep c V k ≫
                (smallBaseChange B S hS f hrep).map l)
        rw [baseChangeLeft_postcompToBaseChange, baseChangeLeft_comp,
          baseChangeLeft_postcompToBaseChange]
        refine hrep.hom_ext ?_ ?_
        · rw [hrep.lift_fst, Functor.map_comp, Category.assoc,
            yoneda_baseChangeMapLeft_comp_fst, hrep.lift_fst]
        · rw [hrep.lift_snd, Category.assoc, baseChangeMapLeft_comp_snd, ← Category.assoc,
            hrep.lift_snd, postcompLeft_comp] }

/-- The counit of the adjunction is the projection $V ×_Y X → V$. -/
theorem smallEtalePostcompBaseChangeAdjunction_counit_left (V : SmallEtale B S hS Y.1) :
    ((smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep).counit.app V).hom.left
      = hrep.snd V.1.hom :=
  Category.id_comp _

/-- The unit of the adjunction is a section of the projection. -/
theorem smallEtalePostcompBaseChangeAdjunction_unit_left_comp_snd
    (c : SmallEtale B S hS X.1) :
    ((smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep).unit.app c).hom.left ≫
        hrep.snd ((smallEtalePostcomp B S hS f hf).obj c).1.hom = 𝟙 c.1.left :=
  hrep.lift_snd _ _ _

/-! ### Functions -/

/-- The homomorphism of rings of functions given by a morphism of schemes over $S$. -/
noncomputable def bigFppfGammaMap {A A' : BigFppfOver B S hS} (g : A ⟶ A') :
    (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (Scheme.Γ.obj (Opposite.op ((BigFppfOver.toScheme B S hS).obj A'))) ⟶
      (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (Scheme.Γ.obj (Opposite.op ((BigFppfOver.toScheme B S hS).obj A))) :=
  (forget₂ CommRingCat.{u} RingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op)

/-- The homomorphism of rings of functions of a composite is the composite of the homomorphisms. -/
theorem bigFppfGammaMap_comp {A A' A'' : BigFppfOver B S hS} (g : A ⟶ A') (g' : A' ⟶ A'') :
    bigFppfGammaMap B S hS (g ≫ g') = bigFppfGammaMap B S hS g' ≫ bigFppfGammaMap B S hS g := by
  simp [bigFppfGammaMap, ← Functor.map_comp]

/-- The homomorphism of rings of functions of an identity is the identity. -/
theorem bigFppfGammaMap_id (A : BigFppfOver B S hS) :
    bigFppfGammaMap B S hS (𝟙 A) = 𝟙 _ := by
  simp [bigFppfGammaMap]

/-! ### Modules -/

/-- The structure sheaf of $X$ is the restriction of the structure sheaf of $Y$ to the étale charts
of $X$. -/
noncomputable abbrev etaleRestrictionSharp :
    smallEtaleRingSheaf B S hS X.1 X.2 ⟶
      ((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS X.1)
        (SmallEtale.topology B S hS Y.1)).obj (smallEtaleRingSheaf B S hS Y.1 Y.2) :=
  𝟙 (smallEtaleRingSheaf B S hS X.1 X.2)

/-- The counit of the adjunction on charts is compatible with the maps of structure sheaves. -/
theorem smallBaseChangeSharp_counit :
    Functor.whiskerRight
        (NatTrans.op (smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep).counit)
        (smallEtaleRingSheaf B S hS Y.1 Y.2).obj =
      (smallBaseChangeSharp B S hS f hrep).hom ≫
        (smallBaseChange B S hS f hrep).op.whiskerLeft
          (etaleRestrictionSharp B S hS f hf).hom := by
  ext U : 2
  exact congrArg (bigFppfGammaMap B S hS)
    (smallEtalePostcompBaseChangeAdjunction_counit_left B S hS f hf hrep U.unop)

/-- The unit of the adjunction on charts is compatible with the maps of structure sheaves. -/
theorem smallBaseChangeSharp_unit :
    (etaleRestrictionSharp B S hS f hf).hom ≫
        (smallEtalePostcomp B S hS f hf).op.whiskerLeft
          (smallBaseChangeSharp B S hS f hrep).hom ≫
        Functor.whiskerRight
          (NatTrans.op (smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep).unit)
          (smallEtaleRingSheaf B S hS X.1 X.2).obj =
      𝟙 (smallEtaleRingSheaf B S hS X.1 X.2).obj := by
  ext U : 2
  refine (Category.id_comp _).trans ?_
  refine Eq.trans ?_ (bigFppfGammaMap_id B S hS _)
  refine Eq.trans (bigFppfGammaMap_comp B S hS
    (((smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep).unit.app U.unop).hom.left)
    (hrep.snd ((smallEtalePostcomp B S hS f hf).obj U.unop).1.hom)).symm ?_
  exact congrArg (bigFppfGammaMap B S hS)
    (smallEtalePostcompBaseChangeAdjunction_unit_left_comp_snd B S hS f hf hrep U.unop)

/-- For an étale representable morphism $f : X → Y$, restriction of modules to $X$ is left adjoint
to the functor $ℱ ↦ (V ↦ ℱ(V ×_Y X))$. -/
noncomputable def etaleModulePullbackSmallBaseChangeAdjunction :
    etaleModulePullback.{u, u} B S hS f hf ⊣
      smallBaseChangeModulePushforward.{u, u} B S hS f hrep :=
  SheafOfModules.pushforwardPushforwardAdj
    (smallEtalePostcompBaseChangeAdjunction B S hS f hf hrep)
    (etaleRestrictionSharp B S hS f hf) (smallBaseChangeSharp B S hS f hrep)
    (smallBaseChangeSharp_counit B S hS f hf hrep)
    (smallBaseChangeSharp_unit B S hS f hf hrep)

end AlgebraicGeometry.Space

end
