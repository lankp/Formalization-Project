/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/FullnessViaSigmaSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartCoversTop
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardIdentityNaturality

/-!
# Morphisms of modules on the site of the charts of étale morphisms

Let `fᵢ : Yᵢ ⟶ X` be étale morphisms of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.MemberSite`: the category of the étale charts of
  the `Yᵢ`, with the morphisms of the charts of `X` that they give.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberRestriction`: the restriction of modules on
  `X` to this site.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isCoverDense_memberFunctor`: for an étale covering,
  this site is dense in the small étale site of `X`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_modulePullback_map_eq_of_naturality`:
  morphisms between the pullbacks of two modules along an étale covering that commute with all
  restrictions between charts are the pullbacks of a morphism.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The site of the charts of the members of a family of algebraic spaces étale over `X`: the pairs
of a member and a chart of it, with the morphisms of the induced charts of `X`. -/
abbrev MemberSite :=
  InducedCategory (SmallEtale B S hS X.1) (memberChart B S hS Yi f hf)

/-- The object of the site of the charts of the members attached to a member of the family and a
chart of that member. -/
abbrev memberPair (i : I) (V : SmallEtale B S hS (Yi i).1) : MemberSite B S hS Yi f hf :=
  ⟨i, V⟩

/-- The functor from the charts of the members to the charts of `X`. -/
abbrev memberFunctor : MemberSite B S hS Yi f hf ⥤ SmallEtale B S hS X.1 :=
  inducedFunctor (memberChart B S hS Yi f hf)

/-- The topology of the charts of the members, restricted from the small étale topology of `X`. -/
abbrev memberTopology : GrothendieckTopology (MemberSite B S hS Yi f hf) :=
  (memberFunctor B S hS Yi f hf).restrictedTopology (SmallEtale.topology B S hS X.1)

/-- The charts of the members of an étale covering are cover dense in the small étale site of `X`.
-/
theorem isCoverDense_memberFunctor
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom)) :
    (memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1) where
  is_cover W := by
    obtain ⟨V, q, hcover⟩ := exists_refinement_of_jointlySurjective B S hS Yi f hf
      (fun x ↦ by
        obtain ⟨i, y, hy⟩ :=
          Set.mem_iUnion.1 (hcov.jointly_surjective.symm ▸ Set.mem_univ x)
        exact ⟨i, y, hy⟩) W
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_ hcover
    rintro Z r ⟨_, b, _, ⟨i⟩, rfl⟩
    exact ⟨⟨⟨i, V i⟩, b, q i, rfl⟩⟩

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The structure sheaf of `X`, read on the charts of the members. -/
abbrev memberRing : Sheaf (memberTopology B S hS Yi f hf) RingCat.{u} :=
  DCAG.DenseSubsiteModules.ringRestriction (memberTopology B S hS Yi f hf)
    (SmallEtale.topology B S hS X.1) (memberFunctor B S hS Yi f hf)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- Restriction of `𝒪_X`-modules to the charts of the members. -/
abbrev memberRestriction :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (memberRing B S hS Yi f hf) :=
  DCAG.DenseSubsiteModules.moduleRestriction (memberTopology B S hS Yi f hf)
    (SmallEtale.topology B S hS X.1) (memberFunctor B S hS Yi f hf)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- The morphism of the charts of `X` underlying a morphism of the site of the charts of the
members. -/
def memberHom {p q : MemberSite B S hS Yi f hf} (k : p ⟶ q) :
    (smallEtalePostcomp B S hS (f p.1) (hf p.1)).obj p.2 ⟶
      (smallEtalePostcomp B S hS (f q.1) (hf q.1)).obj q.2 :=
  k.hom

/-- The étale form of a member of a family of morphisms of the inverse images, read on sections
over a chart of that member as a map of the sections of the two modules over the induced chart of
`X`. -/
def memberChartForm {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (i : I) (V : SmallEtale B S hS (Yi i).1) :
    M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V)) ⟶
      N.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V)) :=
  etaleModulePullbackHomApp B S hS (f i) (hf i) (etaleForm B S hS (f i) (hf i) (w i)) V

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)] in
/-- `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartForm` is the étale form read on
sections over the chart. -/
theorem memberChartForm_eq {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (i : I) (V : SmallEtale B S hS (Yi i).1) :
    memberChartForm B S hS Yi f hf w i V =
      (etaleForm B S hS (f i) (hf i) (w i)).val.app (.op V) :=
  etaleModulePullbackHomApp_eq B S hS (f i) (hf i) (etaleForm B S hS (f i) (hf i) (w i)) V

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)] in
/-- `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartForm` on a section. -/
theorem memberChartForm_apply {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (i : I) (V : SmallEtale B S hS (Yi i).1)
    (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))) :
    memberChartForm B S hS Yi f hf w i V t =
      (etaleForm B S hS (f i) (hf i) (w i)).val.app (.op V) t :=
  etaleModulePullbackHomApp_apply B S hS (f i) (hf i)
    (etaleForm B S hS (f i) (hf i) (w i)) V t

/-- The étale form of a member of a family of morphisms of the inverse images, read on sections
over a chart of that member: a linear map of the sections of the two restrictions of the modules to
the site of the charts of the members. -/
def memberFormApp {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (p : (MemberSite B S hS Yi f hf)ᵒᵖ) :
    ((memberRestriction B S hS Yi f hf).obj M).val.obj p ⟶
      ((memberRestriction B S hS Yi f hf).obj N).val.obj p :=
  memberChartForm B S hS Yi f hf w p.unop.1 p.unop.2

/-- The restriction of a morphism of `𝒪_X`-modules to the site of the charts of the members is, at
a pair of a member of the family and a chart of that member, its étale restriction to that member
read on sections over the chart. -/
theorem memberRestriction_map_val_app {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) (i : I)
    (V : SmallEtale B S hS (Yi i).1) :
    ((memberRestriction B S hS Yi f hf).map φ).val.app
        (.op (memberPair B S hS Yi f hf i V)) =
      ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).map φ).val.app (.op V) :=
  rfl

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)] in
/-- The pairwise condition of a family of morphisms of the inverse images, read as the commuting
naturality square of the readings of their étale forms over two charts of two members of the
family. -/
theorem memberChartForm_naturality_hom
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (hnat : ∀ (i j : I) (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
        (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
          (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))),
      memberChartForm B S hS Yi f hf w j V' (M.val.map k.op t) =
        N.val.map k.op (memberChartForm B S hS Yi f hf w i V t))
    (i j : I) (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    M.val.map k.op ≫ (ModuleCat.restrictScalars
          (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.map k.op).hom).map
        (memberChartForm B S hS Yi f hf w j V') =
      memberChartForm B S hS Yi f hf w i V ≫ N.val.map k.op :=
  PresheafOfModules.naturality_of_apply M.val N.val k.op
    (memberChartForm B S hS Yi f hf w i V) (memberChartForm B S hS Yi f hf w j V')
    (hnat i j V V' k)

/-- A pairwise compatible family of morphisms of the inverse images of two `𝒪_X`-modules, as a
morphism of the restrictions of those modules to the site of the charts of the members. -/
def memberForm
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (hnat : ∀ (i j : I) (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
        (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
          (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))),
      memberChartForm B S hS Yi f hf w j V' (M.val.map k.op t) =
        N.val.map k.op (memberChartForm B S hS Yi f hf w i V t)) :
    (memberRestriction B S hS Yi f hf).obj M ⟶ (memberRestriction B S hS Yi f hf).obj N :=
  DCAG.DenseSubsiteModules.moduleRestrictionHom (memberTopology B S hS Yi f hf)
    (SmallEtale.topology B S hS X.1) (memberFunctor B S hS Yi f hf)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) M N
    (memberFormApp B S hS Yi f hf w)
    fun p q g ↦ memberChartForm_naturality_hom B S hS Yi f hf w hnat p.unop.1 q.unop.1
      p.unop.2 q.unop.2 ((memberFunctor B S hS Yi f hf).map g.unop)

/-- The morphism of the restrictions attached to a pairwise compatible family is, over a pair of a
member of the family and a chart of that member, the reading of the étale form of that member. -/
theorem memberForm_val_app
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (hnat : ∀ (i j : I) (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
        (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
          (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))),
      memberChartForm B S hS Yi f hf w j V' (M.val.map k.op t) =
        N.val.map k.op (memberChartForm B S hS Yi f hf w i V t))
    (p : (MemberSite B S hS Yi f hf)ᵒᵖ) :
    (memberForm B S hS Yi f hf w hnat).val.app p = memberFormApp B S hS Yi f hf w p :=
  rfl

/-- `AlgebraicGeometry.Space.QuasiCoherentDescent.memberFormApp` at a pair of a member of the
family and a chart of that member is the reading of the étale form of that member over the chart.
-/
theorem memberFormApp_memberPair {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (i : I) (V : SmallEtale B S hS (Yi i).1) :
    memberFormApp B S hS Yi f hf w (.op (memberPair B S hS Yi f hf i V)) =
      memberChartForm B S hS Yi f hf w i V :=
  rfl

/-- A morphism of `𝒪_X`-modules restricting to the morphism attached to a pairwise compatible
family has the members of that family as its étale forms. -/
theorem etaleModulePullback_map_eq_etaleForm
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (hnat : ∀ (i j : I) (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
        (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
          (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))),
      memberChartForm B S hS Yi f hf w j V' (M.val.map k.op t) =
        N.val.map k.op (memberChartForm B S hS Yi f hf w i V t))
    (φ : M ⟶ N)
    (hφ : (memberRestriction B S hS Yi f hf).map φ = memberForm B S hS Yi f hf w hnat)
    (i : I) :
    (etaleModulePullback.{u, u} B S hS (f i) (hf i)).map φ =
      etaleForm B S hS (f i) (hf i) (w i) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  obtain ⟨V⟩ := U
  exact (memberRestriction_map_val_app B S hS Yi f hf φ i V).symm.trans
    (((congrArg (fun θ ↦ θ.val.app (.op (memberPair B S hS Yi f hf i V))) hφ).trans
        (memberForm_val_app B S hS Yi f hf w hnat
          (.op (memberPair B S hS Yi f hf i V)))).trans
      ((memberFormApp_memberPair B S hS Yi f hf w i V).trans
        (memberChartForm_eq B S hS Yi f hf w i V)))

/-- If the site of the charts is dense in the small étale site of `X`, the restriction of
`𝒪_X`-modules to it is full. -/
theorem full_memberRestriction : (memberRestriction B S hS Yi f hf).Full :=
  DCAG.DenseSubsiteModules.full_moduleRestriction (memberTopology B S hS Yi f hf)
    (SmallEtale.topology B S hS X.1) (memberFunctor B S hS Yi f hf)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

end CoverDense

include hf in
/-- A pairwise compatible family of morphisms of the inverse images of two `𝒪_X`-modules along an
étale covering of `X` is the family of the inverse images of a morphism of those modules. -/
theorem exists_modulePullback_map_eq_of_naturality
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom))
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (w : ∀ i, (modulePullback B S hS (f i)).obj M ⟶ (modulePullback B S hS (f i)).obj N)
    (hnat : ∀ (i j : I) (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
        (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
          (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj V))),
      memberChartForm B S hS Yi f hf w j V' (M.val.map k.op t) =
        N.val.map k.op (memberChartForm B S hS Yi f hf w i V t)) :
    ∃ φ : M ⟶ N, ∀ i, (modulePullback B S hS (f i)).map φ = w i := by
  have := isCoverDense_memberFunctor B S hS Yi f hf hcov
  have := full_memberRestriction B S hS Yi f hf
  obtain ⟨φ, hφ⟩ := (memberRestriction B S hS Yi f hf).map_surjective
    (memberForm B S hS Yi f hf w hnat)
  exact ⟨φ, fun i ↦ map_eq_of_etaleForm_eq B S hS (f i) (hf i) φ (w i)
    (etaleModulePullback_map_eq_etaleForm B S hS Yi f hf w hnat φ hφ i)⟩

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
