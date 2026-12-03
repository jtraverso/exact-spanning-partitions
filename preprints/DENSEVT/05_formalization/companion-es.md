# Suplemento formal de Particiones de grafos vértice-transitivos densos en caminos y ciclos de órdenes prescritos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · ORCID [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · 3 de diciembre de 2026  
DOI <https://doi.org/10.5281/zenodo.24787861>  
<https://github.com/jtraverso/exact-spanning-partitions>

## Resumen

El desarrollo en Lean verifica el enunciado cuantitativo del manuscrito para un anfitrión finito, conexo y vértice-transitivo. Para cada componente, el testigo da los vértices en el orden en que se recorren. Lean comprueba que cada paso usa una arista disponible y que las componentes cubren, sin repetición, todos los vértices restantes. Un testigo de ciclo incluye la arista de cierre. Las distancias entre marcas cuentan aristas.

[Proyecto Lean completo](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/05_formalization/SL-A13-X06-Lean-v1.3.zip) · [Manuscrito](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-es.pdf) · [Auditoría](https://github.com/jtraverso/exact-spanning-partitions/blob/main/publication/AUDIT.md)

## Correspondencia con el manuscrito

Las quince declaraciones de esta sección pertenecen al espacio de nombres `DenseVTSpanning`. La auditoría de axiomas las enumera individualmente. El archivo de enunciados independientes y el módulo de la solución tienen conjuntos disjuntos de dependencias locales.

- `e12d_proof` corresponde al Teorema 2.1. La partición preseleccionada admite toda solicitud compatible.
- `e17_proof` corresponde al Teorema 2.2. Los vértices de ramificación y las longitudes prescritas dan una subdivisión generadora.
- `e18Upper_proof` corresponde a los Teoremas 2.1 y 2.2. Las dos conclusiones comparten una partición, con el umbral de orden en sexta potencia y el presupuesto cúbico de fallas.
- `e18Lower_proof` corresponde a la Proposición 2.3. Las expansiones arbitrariamente grandes de ciclos impares descartan umbrales universales menores.
- `x06_anchored` corresponde al Corolario 2.4. Las componentes marcadas y ordinarias coexisten.
- `anchorPhysical_exact_gaps` corresponde al Corolario 2.4. Las marcas consecutivas quedan a las distancias cíclicas prescritas, con una vuelta completa si hay una sola marca.
- `x06_short_odd_gaps_impossible` corresponde a la sección 9.2. Una distancia impar menor que el ciclo de base es imposible entre marcas de una misma fibra.
- `one_spanning_cycle_of_routes` corresponde a la sección 9.3. Una solicitud de un ciclo generador da un ciclo hamiltoniano.
- `slA13_hamiltonian_five_sixths` corresponde al Corolario 2.5. La cota de grado implica `SimpleGraph.IsHamiltonian` para todo anfitrión de orden suficientemente grande, con un umbral absoluto.
- `review_global_fault_budget` corresponde al Corolario 2.6. Contar cada arista eliminada una vez controla el presupuesto que depende de la partición, incluido el costo de reservar las raíces.
- `review_uniform` corresponde a los Teoremas 2.1 y 2.2 y los Corolarios 2.4, 2.7 y 2.8. Una sola partición y las mismas constantes sirven para caminos, subdivisiones, marcas y factores de ciclos. En los Corolarios 2.7 y 2.8, la declaración prueba la suficiencia. La necesidad se demuestra en el manuscrito contando, en cada componente alternante, los vértices que corresponden a cada parte.
- `review_hamiltonian_all_orders` corresponde al Corolario 2.5. Un coeficiente absoluto en la cota de grado absorbe la restricción para órdenes pequeños.
- `review_isolated_survivor_obstruction` corresponde a la Observación 8.1. Un vértice restante aislado impide un ciclo generador.
- `review_neighborhood_cycle_obstruction` corresponde a la Observación 8.1. Eliminar una vecindad completa deja una solicitud compatible de un ciclo sin realización bajo las hipótesis indicadas de orden y no bipartición.
- `review_linear_fault_obstruction` corresponde a la Observación 8.1. Para cada densidad del rango y ambos umbrales solicitados se obtiene una expansión con el grado indicado y la vecindad eliminada.

La interfaz `E18Upper`, reproducida en el Apéndice C, acota dos umbrales enteros multiplicados por la sexta potencia de la densidad. Elevarlos a la misma cota redondeada da el enunciado de la sección 2. El resultado `ReviewUniform` incluye las solicitudes marcadas y las de una componente. La tabla de la sección 4.3 registra las pérdidas de parámetros de la prueba escrita.

## Verificaciones complementarias

En el prisma de cliques citado después del Corolario 2.6, `ConnectorPrism.surviving_adj` identifica las aristas restantes y `ConnectorPrism.clique_prism_example` verifica que eliminar el emparejamiento vertical separa los bloques densos.

En la Observación 8.1, `failedStar_card` cuenta las aristas no dirigidas de la estrella eliminada y `failedStar_blocks_routes` excluye una partición generadora en componentes de orden al menos dos. La declaración `review_linear_edge_fault_obstruction` construye expansiones arbitrariamente grandes de ciclos impares donde eliminar la estrella impide realizar una solicitud compatible de un ciclo. La demostración escrita calcula el costo para cualquier partición admisible.

En la sección 7.3, `disjoint_surviving_connectors` elige las aristas de conexión que sobreviven. La cota de carga por celda se obtiene de `connector_incidences_of_type_load`. En la sección 3.2, la admisibilidad del manuscrito se compara con la alcanzabilidad `SameLift` del predicado formalizado `Admissible`.

## Trabajos anteriores y reproducción

La colección anterior del autor contiene el intercambio en una sola escalera y un antecedente de muestreo robusto con fracción fija. Aquí realizamos varios intercambios en un ciclo generador para absorber caminos residuales y demostramos las estimaciones de tamaño exacto y de grados. [Registro de Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000032&version=1)

El autor formalizó la parte de existencia de un ciclo hamiltoniano del teorema a densidad fija de Christofides, Hladký y Máthé. La prueba actual, uniforme en la densidad, usa módulos propios y Mathlib. [Formalización anterior](https://github.com/jtraverso/dense-vertex-transitive-hamiltonicity/tree/ec4ba5d3c380d73889c17dfc35a397427718756b)

El archivo fija Lean 4.35.0 y la revisión de Mathlib e incluye los módulos de prueba, el comparador y las instrucciones. Los registros de Lean, Comparator y Nanoda corresponden a la revisión `16979196fd60`. Cada ejemplo complementario tiene su propio registro. [Verificación](https://github.com/jtraverso/exact-spanning-partitions/tree/main/preprints/DENSEVT/02_validation/lean) · [Sumas SHA-256](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/04_integrity/SHA256SUMS)
