import GraphFormalization.Foundations.PlanarityBounds
import GraphFormalization.Coloring.FiveColor.PortPlacement
import GraphFormalization.Embeddings.BoundaryGluing
import GraphFormalization.Topology.WhitneyUniqueEmbedding

/-!
# Public planarity declarations

The exports below provide short names for definitions and results in
`GraphFormalization`.
-/

namespace Planarity

-- Connectivity, planarity, and the two forbidden graphs
export GraphFormalization (
  K5 K33 RotationSystem SphericalRotationSystem
  ConnectedPlaneEmbedding IsConnectedPlanar IsPlanar
  isPlanar_iff_no_K5_no_K33_topologicalMinor)

-- Rotation systems and the transfer of planarity through subdivisions
export GraphFormalization.RotationSystem (
  nonempty_treeCotreeCertificate_iff_euler
  faceCard_deleteEdge_cases faceCard_deleteEdge_add_one_iff)
export GraphFormalization.TopologicalMinor (Model HasTopologicalMinor)
export GraphFormalization.TopologicalMinor.Model (
  faceEquivSuppressInternalVertex exists_sphericalRotationSystem_of_isPlanar)

-- The bridge-conflict alternative
export GraphFormalization.CycleBridge (Cycle)
export GraphFormalization.CycleBridge.Cycle (sideAssignment_or_kuratowski)

-- Peripheral cycles and combinatorial embedding uniqueness
export GraphFormalization.Whitney (
  deleteVertices ThreeVertexConnected IsInducedCycleWalk IsPeripheralWalk)
export GraphFormalization.Whitney.FaceOrbit (
  boundaryEdges isPeripheralWalk_iff_existsUnique_face
  whitney_unique rotation_eq_or_eq_inv_of_three_vertex_connected)

-- Realizations and sphere embeddings
export GraphFormalization.Whitney.FaceOrbit (
  GraphCell graphVertex graphSegment graphRealizationSet GraphRealization
  IncidenceCell flagPoint incidenceRealizationSet IncidenceRealization
  graphInclusion whitney_incidenceRealizationHomeomorph
  whitney_homeomorph_graphInclusion)
export GraphFormalization.Whitney.FaceOrbit.FaceRealization (
  StandardSphere SphereEmbeddable ComplementRegion edgeTrace
  jordanDiskPair_of_circle jordanDiskPair_of_isArcPolygon
  isPlanar_of_sphere_embedding fiveColorable_of_sphereEmbeddable
  isPeripheralWalk_iff_exists_region_of_embedding
  whitney_sphere_unique_of_embeddings
  whitney_sphere_unique_of_isPlanar exists_sphere_homeomorph_of_isPlanar)

end Planarity

namespace Planarity.IsPlanar

export GraphFormalization.IsPlanar (fiveColorable)

end Planarity.IsPlanar

namespace Planarity.SphereEmbeddable

export GraphFormalization.Whitney.FaceOrbit.FaceRealization.SphereEmbeddable (isPlanar)

end Planarity.SphereEmbeddable
