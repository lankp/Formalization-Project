/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuasicoherentAlgebraFinitePresentationColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineSectionsOfColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteAlgebraSurjectiveSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GeneratedIdealQuotientAlgebra
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeSubmoduleQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SymmetricSectionsAlgebraAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# A quasi-coherent algebra as a filtered colimit of algebras of finite presentation

Let `𝒜` be a quasi-coherent algebra on an algebraic space `X` whose underlying module is a filtered
colimit of modules `F_k` of finite presentation, and let `J_k` be the kernel of `Sym(F_k) ⟶ 𝒜`. For
a finite type quasi-coherent submodule `E` of `J_k` the quotient `Sym(F_k)/(E)` is quasi-coherent of
finite presentation, and `𝒜` is the filtered colimit of these quotients over the pairs `(k, E)` in
the category of all algebra sheaves on `X`.

## Main definitions

* `AlgebraicGeometry.Space.FPAlgColim.Idx`: the index: a pair `(k, E)` of an index of the
  presentation and a finite type quasi-coherent submodule of `J_k`.
* `AlgebraicGeometry.Space.FPAlgColim.diagram`: the diagram `(k, E) ↦ Sym(F_k)/(E)`.
* `AlgebraicGeometry.Space.FPAlgColim.coconeι`: the cocone of the morphisms `Sym(F_k)/(E) ⟶ 𝒜`
  induced by `ψ_k`.

## Main results

* `AlgebraicGeometry.Space.FPAlgColim.nonempty_isColimit`: on a quasi-compact and quasi-separated
  algebraic space, if `K` is filtered, `F_k ⟶ 𝒜` is a colimit cocone and every `F_k` and `𝒜` are
  quasi-coherent, then the cocone of the morphisms `Sym(F_k)/(E) ⟶ 𝒜` is a colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace FPAlgColim

variable {𝒜 : AlgebraSheaf.{u, u} B S hS F hF} {K : Type u} [SmallCategory K]
  {D : K ⥤ Modules.{u, u} B S hS F hF}
  (φ : D ⟶ (Functor.const K).obj (AlgebraSheaf.underlyingModule 𝒜))

/-- The sections map of a composite of algebra sheaf morphisms is the composite of the sections
maps. -/
theorem comp_right_app_apply {A C E : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) (g : C ⟶ E)
    (U : (SmallEtale B S hS F)ᵒᵖ) (x : A.right.obj.obj U) :
    (f ≫ g).right.hom.app U x = g.right.hom.app U (f.right.hom.app U x) :=
  rfl

/-- The morphism of algebras `Sym(F_k) ⟶ 𝒜` extending the leg `φ_k`. -/
noncomputable def ψ (k : K) : SymSections.algebra (D.obj k) ⟶ 𝒜 :=
  SymSections.lift (φ.app k)

/-- For `f : k ⟶ k'`, the composite `Sym(F_k) ⟶ Sym(F_{k'}) ⟶ 𝒜` is `ψ_k`. -/
theorem map_comp_ψ {k k' : K} (f : k ⟶ k') : SymSections.map (D.map f) ≫ ψ φ k' = ψ φ k := by
  rw [ψ, ψ, SymSections.map_lift]
  congr 1
  simp

/-- The kernel `J_k` of `ψ_k`, as a module. -/
noncomputable def J (k : K) : Modules.{u, u} B S hS F hF :=
  SheafOfModules.kerObj (AlgebraSheaf.underlyingModuleMap (ψ φ k))

/-- The inclusion `J_k ⟶ Sym(F_k)`. -/
noncomputable def ι (k : K) :
    J φ k ⟶ AlgebraSheaf.underlyingModule (SymSections.algebra (D.obj k)) :=
  SheafOfModules.kerIota _

/-- The inclusion `J_k ⟶ Sym(F_k)` is a monomorphism. -/
instance (k : K) : Mono (ι φ k) := SheafOfModules.mono_kerIota _

/-- A section of `J_k` is sent to zero by `ψ_k`. -/
theorem ψ_ι_apply (k : K) (U : (SmallEtale B S hS F)ᵒᵖ) (z : (J φ k).val.obj U) :
    (ψ φ k).right.hom.app U ((ι φ k).val.app U z) = 0 :=
  (SheafOfModules.mem_kerSubmodule _ U z.1).1 z.2

/-- The map of kernels `J_k ⟶ J_{k'}` induced by `k ⟶ k'`. -/
noncomputable def jmap {k k' : K} (f : k ⟶ k') : J φ k ⟶ J φ k' :=
  SheafOfModules.kerLift
    (ι φ k ≫ AlgebraSheaf.underlyingModuleMap (SymSections.map (D.map f))) (by
      ext U z
      exact (ConcreteCategory.congr_hom
        (congrArg (fun g ↦ g.right.hom.app U) (map_comp_ψ φ f))
        (show (SymSections.algebra (D.obj k)).right.obj.obj U from z.1)).trans
        (ψ_ι_apply φ k U z))

/-- The map `J_k ⟶ J_{k'}` is the restriction of `Sym(F_k) ⟶ Sym(F_{k'})`. -/
theorem ι_jmap_apply {k k' : K} (f : k ⟶ k') (U : (SmallEtale B S hS F)ᵒᵖ)
    (z : (J φ k).val.obj U) :
    (ι φ k').val.app U ((jmap φ f).val.app U z) =
      (SymSections.map (D.map f)).right.hom.app U ((ι φ k).val.app U z) :=
  rfl

/-! ### The index category -/

/-- The index: a pair `(k, E)` of an index of the presentation and a finite type quasi-coherent
submodule of `J_k`. -/
structure Idx where
  /-- The index of the presentation. -/
  k : K
  /-- The finite type quasi-coherent submodule of the kernel. -/
  E : FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k)

variable {φ}

/-- The inclusion `E ⟶ Sym(F_k)`. -/
noncomputable def n (i : Idx φ) : Subobject.underlying.obj i.E.obj ⟶
    AlgebraSheaf.underlyingModule (SymSections.algebra (D.obj i.k)) :=
  i.E.obj.arrow ≫ ι φ i.k

/-- A morphism `(k, E) ⟶ (k', E')`: a morphism `k ⟶ k'` carrying the ideal generated by `E` into the
one generated by `E'`. -/
def Hom (i j : Idx φ) :=
  {f : i.k ⟶ j.k // ∀ U, GenQuot.sectionIdeal (n i) U ≤
    (GenQuot.sectionIdeal (n j) U).comap ((SymSections.map (D.map f)).right.hom.app U).hom}

/-- The category of pairs `(k, E)`, with composition that of `K`. -/
instance category : Category (Idx φ) where
  Hom := Hom
  id i := ⟨𝟙 i.k, fun U x hx ↦ by
    rw [Ideal.mem_comap, D.map_id, SymSections.map_id]
    exact hx⟩
  comp f g := ⟨f.1 ≫ g.1, fun U x hx ↦ by
    rw [Ideal.mem_comap, D.map_comp, SymSections.map_comp]
    exact Ideal.mem_comap.1 (g.2 U (Ideal.mem_comap.1 (f.2 U hx)))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-! ### Filteredness -/

section Filtered

/-- The abelian structure on the category of modules on `X`, at universe `u`. -/
noncomputable local instance (priority := high) abelianModules :
    Abelian (Modules.{u, u} B S hS F hF) :=
  SheafOfModules.instAbelian _

/-- The image of a morphism out of a module of finite type is of finite type. -/
theorem isFiniteType_imageSubobject_of_isFiniteType {M N : Modules.{u, u} B S hS F hF} (g : M ⟶ N)
    (hM : M.IsFiniteType) :
    (Subobject.underlying.obj (imageSubobject g)).IsFiniteType :=
  DCAG.SheafOfModules.isFiniteType_of_epi
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
    (factorThruImageSubobject g) hM

/-- The index category of pairs `(k, E)` is essentially small. -/
theorem essentiallySmall : EssentiallySmall.{u} (Idx φ) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  have : ∀ k, Small.{u} (FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k)) := fun k ↦
    small_of_injective (f := fun E : FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k) ↦
      E.obj) fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h
  have : Small.{u} (Idx φ) := by
    refine small_of_injective
      (f := fun i : Idx φ ↦ (⟨i.k, i.E⟩ : Σ k, FiniteTypeQuasicoherentSubobject B S hS F hF
        (J φ k))) ?_
    rintro ⟨k, E⟩ ⟨k', E'⟩ h
    cases h
    rfl
  exact essentiallySmall_of_small_of_locallySmall _

variable (φ) in
/-- If every `F_k` and `𝒜` are quasi-coherent, then the kernel `J_k` is quasi-coherent. -/
theorem isQuasicoherentOnSite_J (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite)
    (h𝒜 : 𝒜.IsQuasicoherent) (k : K) : (J φ k).IsQuasicoherentOnSite := by
  have := isClosedUnderKernels_quasicoherentSheaves B S hS F hF
  have h1 : (AlgebraSheaf.underlyingModule (SymSections.algebra (D.obj k))).IsQuasicoherentOnSite :=
    SymSections.isQuasicoherent_algebra _ (hD k)
  have h2 : (kernel (AlgebraSheaf.underlyingModuleMap (ψ φ k))).IsQuasicoherentOnSite :=
    ObjectProperty.prop_kernel _ _ h1 h𝒜
  exact ObjectProperty.prop_of_iso _
    (IsLimit.conePointUniqueUpToIso (SheafOfModules.kerIsLimit _) (kernelIsKernel _)).symm h2

variable (φ) in
/-- A section of a submodule `E ⊆ J_k`, pushed to `Sym(F_{k'})`, comes from any submodule of
`J_{k'}` containing the image of `E`. -/
theorem exists_eq_of_imageSubobject_le {k k' : K} (f : k ⟶ k') (E : Subobject (J φ k))
    (E' : Subobject (J φ k')) (h : imageSubobject (E.arrow ≫ jmap φ f) ≤ E')
    (U : (SmallEtale B S hS F)ᵒᵖ) (z : (Subobject.underlying.obj E).val.obj U) :
    ∃ z' : (Subobject.underlying.obj E').val.obj U,
      (ι φ k').val.app U (E'.arrow.val.app U z') =
        (SymSections.map (D.map f)).right.hom.app U ((ι φ k).val.app U (E.arrow.val.app U z)) := by
  refine ⟨(Subobject.ofLE _ _ h).val.app U
    ((factorThruImageSubobject (E.arrow ≫ jmap φ f)).val.app U z), ?_⟩
  have h3 : factorThruImageSubobject (E.arrow ≫ jmap φ f) ≫ Subobject.ofLE _ _ h ≫ E'.arrow =
      E.arrow ≫ jmap φ f := by
    rw [Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  exact congrArg ((ι φ k').val.app U)
    (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.val.app U) h3) z)

/-- If `E'` contains the image of `E` under `f : k ⟶ k'`, then `Sym(F_k) ⟶ Sym(F_{k'})` carries the
ideal generated by `E` into the one generated by `E'`. -/
theorem le_comap_of_imageSubobject_le {i j : Idx φ} (f : i.k ⟶ j.k)
    (h : imageSubobject (i.E.obj.arrow ≫ jmap φ f) ≤ j.E.obj) (U : (SmallEtale B S hS F)ᵒᵖ) :
    GenQuot.sectionIdeal (n i) U ≤
      (GenQuot.sectionIdeal (n j) U).comap ((SymSections.map (D.map f)).right.hom.app U).hom := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := exists_eq_of_imageSubobject_le φ f i.E.obj j.E.obj h U z
  exact Ideal.mem_comap.2 (Ideal.subset_span ⟨z', hz'⟩)

/-- The morphism `(k, E) ⟶ (k', E')` attached to `f : k ⟶ k'` when `E'` contains the image of `E`.
-/
def homOfImageLE {i j : Idx φ} (f : i.k ⟶ j.k)
    (h : imageSubobject (i.E.obj.arrow ≫ jmap φ f) ≤ j.E.obj) : i ⟶ j :=
  ⟨f, le_comap_of_imageSubobject_le f h⟩

variable (φ) in
/-- The image of a finite type quasi-coherent submodule of `J_k` in `J_{k'}`. -/
noncomputable def imageFT (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite) (h𝒜 : 𝒜.IsQuasicoherent)
    {k k' : K} (E : FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k)) (f : k ⟶ k') :
    FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k') :=
  ⟨imageSubobject (E.obj.arrow ≫ jmap φ f),
    ⟨isQuasicoherentOnSite_imageSubobject B S hS F hF
      (isClosedUnderKernels_quasicoherentSheaves B S hS F hF)
      (isClosedUnderCokernels_quasicoherentSheaves B S hS F hF) _ E.property.1
      (isQuasicoherentOnSite_J φ hD h𝒜 k'),
    isFiniteType_imageSubobject_of_isFiniteType (E.obj.arrow ≫ jmap φ f) E.property.2⟩⟩

/-- If every `F_k` and `𝒜` are quasi-coherent, the finite type quasi-coherent submodules of `J_k`
form a filtered category. -/
private theorem isFiltered_subobject_J (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite)
    (h𝒜 : 𝒜.IsQuasicoherent) (k : K) :
    IsFiltered (FiniteTypeQuasicoherentSubobject B S hS F hF (J φ k)) :=
  have := isQuasicoherentOnSite_J φ hD h𝒜 k
  isFiltered_finiteTypeQuasicoherentSubobject B S hS F hF (J φ k)

/-- If `K` is filtered and every `F_k` and `𝒜` are quasi-coherent, then the index category of pairs
`(k, E)` is filtered. -/
theorem isFiltered [IsFiltered K] (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite)
    (h𝒜 : 𝒜.IsQuasicoherent) : IsFiltered (Idx φ) := by
  have hJ := isFiltered_subobject_J (φ := φ) hD h𝒜
  have : Nonempty (Idx φ) := by
    obtain ⟨k⟩ : Nonempty K := IsFiltered.nonempty
    obtain ⟨E⟩ := (hJ k).nonempty
    exact ⟨⟨k, E⟩⟩
  refine { cocone_objs := fun i j ↦ ?_, cocone_maps := fun i j f g ↦ ?_ }
  · let k := IsFiltered.max i.k j.k
    let A₁ := imageFT φ hD h𝒜 i.E (IsFiltered.leftToMax i.k j.k)
    let A₂ := imageFT φ hD h𝒜 j.E (IsFiltered.rightToMax i.k j.k)
    have := hJ k
    exact ⟨⟨k, IsFiltered.max A₁ A₂⟩,
      homOfImageLE (j := ⟨k, IsFiltered.max A₁ A₂⟩) _ (leOfHom (IsFiltered.leftToMax A₁ A₂).hom),
      homOfImageLE (j := ⟨k, IsFiltered.max A₁ A₂⟩) _ (leOfHom (IsFiltered.rightToMax A₁ A₂).hom),
      trivial⟩
  · let k := IsFiltered.coeq f.1 g.1
    let A := imageFT φ hD h𝒜 j.E (IsFiltered.coeqHom f.1 g.1)
    exact ⟨⟨k, A⟩, homOfImageLE (j := ⟨k, A⟩) (IsFiltered.coeqHom f.1 g.1) le_rfl,
      Subtype.ext (IsFiltered.coeq_condition f.1 g.1)⟩

end Filtered

/-! ### The diagram and its cocone -/

variable (φ) in
/-- The diagram `(k, E) ↦ Sym(F_k)/(E)`. -/
noncomputable def diagram : Idx φ ⥤ AlgebraSheaf.{u, u} B S hS F hF where
  obj i := GenQuot.algebra hF (n i)
  map {i j} f := GenQuot.map hF (n i) (SymSections.map (D.map f.1)) f.2
  map_id i := GenQuot.hom_ext (n i) fun U a ↦ by
    refine (GenQuot.map_app_unit (n i) _ _ U a).trans ?_
    exact congrArg (fun g ↦ (GenQuot.unit (n i)).app U (GenQuot.mk (n i) U (g.right.hom.app U a)))
      ((congrArg SymSections.map (D.map_id i.k)).trans (SymSections.map_id _))
  map_comp {i j l} f g := GenQuot.hom_ext (n i) fun U a ↦ by
    rw [comp_right_app_apply]
    refine (GenQuot.map_app_unit (n i) _ _ U a).trans ?_
    refine Eq.trans ?_ (congrArg _ (GenQuot.map_app_unit (n i) _ _ U a)).symm
    refine Eq.trans ?_ (GenQuot.map_app_unit (n j) _ _ U _).symm
    exact congrArg (fun g ↦ (GenQuot.unit (n l)).app U (GenQuot.mk (n l) U (g.right.hom.app U a)))
      ((congrArg SymSections.map (D.map_comp f.1 g.1)).trans (SymSections.map_comp _ _))

/-- A section of `E ⊆ J_k` is sent to zero by `ψ_k`. -/
theorem kills (i : Idx φ) (U : (SmallEtale B S hS F)ᵒᵖ)
    (m : (Subobject.underlying.obj i.E.obj).val.obj U) :
    (ψ φ i.k).right.hom.app U ((n i).val.app U m) = 0 :=
  ψ_ι_apply φ i.k U _

variable (φ) in
/-- The cocone of the morphisms `Sym(F_k)/(E) ⟶ 𝒜` induced by `ψ_k`. -/
noncomputable def coconeι : diagram φ ⟶ (Functor.const (Idx φ)).obj 𝒜 where
  app i := GenQuot.lift hF (n i) (ψ φ i.k) (kills i)
  naturality {i j} f := by
    refine (GenQuot.hom_ext (n i) fun U a ↦ ?_).trans (Category.comp_id _).symm
    refine (congrArg ((GenQuot.lift hF (n j) (ψ φ j.k) (kills j)).right.hom.app U)
      (GenQuot.map_app_unit (n i) (SymSections.map (D.map f.1)) f.2 U a)).trans ?_
    refine (GenQuot.lift_app_unit (n j) (ψ φ j.k) (kills j) U _).trans ?_
    refine Eq.trans ?_ (GenQuot.lift_app_unit (n i) (ψ φ i.k) (kills i) U a).symm
    exact ConcreteCategory.congr_hom (congrArg (fun g ↦ g.right.hom.app U) (map_comp_ψ φ f.1)) a

/-- If every `F_k` is quasi-coherent, then each `Sym(F_k)/(E)` is quasi-coherent. -/
theorem isQuasicoherent_diagram_obj (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite) (i : Idx φ) :
    ((diagram φ).obj i).IsQuasicoherent :=
  GenQuot.isQuasicoherent_algebra (n i) (SymSections.isQuasicoherent_algebra _ (hD i.k))
    i.E.property.1

/-- If every `F_k` is quasi-coherent and of finite presentation on the site, then each
`Sym(F_k)/(E)` is of finite presentation. -/
theorem isFinitePresentation_diagram_obj (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite)
    (hfp : ∀ k, SheafOfModules.IsFinitePresentationOnSite (D.obj k)) (i : Idx φ) :
    ((diagram φ).obj i).IsFinitePresentation :=
  GenQuot.isFinitePresentation_algebra (n i) (SymSections.isQuasicoherent_algebra _ (hD i.k))
    (SymSections.isFinitePresentation_algebra _ (hD i.k) (hfp i.k)) i.E.property.1
    (DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ i.E.property.2)

variable (φ) in
/-- A section of `Sym(F_k)` over an affine chart which vanishes in `𝒜` lies in the ideal generated
by a quasi-coherent submodule of finite type of `J_k` that contains a given one. -/
private theorem exists_ge_genQuot_mk_eq_zero (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite)
    (h𝒜 : 𝒜.IsQuasicoherent) (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F) (i : Idx φ)
    {U : SmallEtale B S hS F} (hU : IsAffine (chartScheme U))
    (w : (SymSections.algebra (D.obj i.k)).right.obj.obj (op U))
    (hw : (ψ φ i.k).right.hom.app (op U) w = 0) :
    ∃ (j : Idx φ) (f : i ⟶ j),
      GenQuot.mk (n j) (op U) ((SymSections.map (D.map f.1)).right.hom.app (op U) w) = 0 := by
  let wJ : (J φ i.k).val.obj (op U) := ⟨w, (SheafOfModules.mem_kerSubmodule _ _ _).2 hw⟩
  obtain ⟨hcol⟩ :=
    (isFiltered_and_nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_qcqs
      ⟨F, hF⟩ hqc hqs (J φ i.k) (hF := isQuasicoherentOnSite_J φ hD h𝒜 i.k)).2
  have := isFiltered_subobject_J (φ := φ) hD h𝒜 i.k
  obtain ⟨E, z, hz⟩ := exists_eq_of_isColimit_of_mono
    (finiteTypeQuasicoherentSubobjectCocone B S hS F hF (J φ i.k)).ι hcol
    (fun E ↦ (inferInstance : Mono E.obj.arrow)) hU wJ
  let A₁ := imageFT φ hD h𝒜 i.E (𝟙 i.k)
  let A₂ := imageFT φ hD h𝒜 E (𝟙 i.k)
  let j : Idx φ := ⟨i.k, IsFiltered.max A₁ A₂⟩
  refine ⟨j, homOfImageLE (j := j) (𝟙 i.k) (leOfHom (IsFiltered.leftToMax A₁ A₂).hom), ?_⟩
  obtain ⟨z', hz'⟩ := exists_eq_of_imageSubobject_le φ (𝟙 i.k) E.obj j.E.obj
    (leOfHom (IsFiltered.rightToMax A₁ A₂).hom) (op U) z
  have hz₂ := hz'.trans (congrArg ((SymSections.map (D.map (𝟙 i.k))).right.hom.app (op U))
    (congrArg Subtype.val hz))
  exact (congrArg (GenQuot.mk (n j) (op U)) hz₂.symm).trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨z', rfl⟩))

/-- On a quasi-compact and quasi-separated algebraic space, if `K` is filtered, `F_k ⟶ 𝒜` is a
colimit cocone and every `F_k` and `𝒜` are quasi-coherent, then the cocone of the morphisms
`Sym(F_k)/(E) ⟶ 𝒜` is a colimit. -/
theorem nonempty_isColimit [IsFiltered K] (hc : IsColimit (Cocone.mk _ φ))
    (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite) (h𝒜 : 𝒜.IsQuasicoherent)
    (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F) :
    Nonempty (IsColimit (Cocone.mk 𝒜 (coconeι φ))) := by
  have := isFiltered hD h𝒜 (φ := φ)
  refine AlgebraSheaf.nonempty_isColimit_of_affineChartSections _ (fun U hU x ↦ ?_)
    (fun U hU i a b hab ↦ ?_)
  · obtain ⟨k, y, hy⟩ := exists_eq_of_isColimit_of_isQuasicoherentOnSite φ hc hD h𝒜 hU x
    obtain ⟨E₀⟩ := (isFiltered_subobject_J (φ := φ) hD h𝒜 k).nonempty
    refine ⟨⟨k, E₀⟩, (GenQuot.unit (n (φ := φ) ⟨k, E₀⟩)).app (op U)
      (GenQuot.mk _ (op U) (SymSections.genApp (D.obj k) (op U) y)), ?_⟩
    exact (GenQuot.lift_app_unit _ _ _ _ _).trans
      ((SymSections.gen_lift_apply (φ.app k) (op U) y).trans hy)
  · obtain ⟨q, hq⟩ := (GenQuot.bijective_unit_app (n i)
      (SymSections.isQuasicoherent_algebra _ (hD i.k)) i.E.property.1 U hU).2 (a - b)
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h0 : (ψ φ i.k).right.hom.app (op U) w = 0 :=
      (GenQuot.lift_app_unit (n i) (ψ φ i.k) (kills i) (op U) w).symm.trans
        ((congrArg ((coconeι φ |>.app i).right.hom.app (op U)) hq).trans
          ((map_sub ((coconeι φ |>.app i).right.hom.app (op U)).hom a b).trans
            (sub_eq_zero.2 hab)))
    obtain ⟨j, f, h0'⟩ := exists_ge_genQuot_mk_eq_zero φ hD h𝒜 hqc hqs i hU w h0
    refine ⟨j, f, sub_eq_zero.1 ((map_sub _ a b).symm.trans ?_)⟩
    refine (congrArg _ hq.symm).trans ((GenQuot.map_app_unit (n i) _ _ (op U) w).trans ?_)
    exact (congrArg _ h0').trans (map_zero _)

end FPAlgColim

end AlgebraicGeometry.Space

end
