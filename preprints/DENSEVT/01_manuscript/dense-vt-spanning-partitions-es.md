# Particiones de grafos vértice-transitivos densos en caminos y ciclos de órdenes prescritos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · ORCID [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · 3 de diciembre de 2026  
DOI <https://doi.org/10.5281/zenodo.24787861>  
<https://github.com/jtraverso/exact-spanning-partitions>

## Resumen

Sea $G$ un grafo vértice-transitivo conexo de orden $n$ y grado $d\ge\alpha n$, con $0<\alpha\le1/2$. Cuando se eliminan vértices y aristas, demostramos que es posible repartir todos los vértices restantes entre caminos y ciclos de órdenes prescritos, aun si se fijan los dos extremos de cada camino. Existen constantes absolutas $C,c>0$ para las cuales basta exigir que cada componente tenga al menos $C\alpha^{-6}$ vértices y que el costo conjunto de las fallas no supere $c\alpha^3n$. El costo se mide respecto de una partición en bloques que se elige de antemano. Si el grafo es bipartito, bastan las condiciones necesarias de paridad y balance. A densidad fija, el número de componentes puede crecer linealmente con el orden del grafo. La construcción también permite fijar las raíces y las longitudes de los caminos de una subdivisión generadora, o distribuir marcas a distancias prescritas en varios ciclos que comparten la partición con los caminos. Las expansiones de ciclos impares muestran que el umbral universal para el orden de las componentes debe crecer al menos linealmente en $\alpha^{-1}$.

**Palabras clave.** Grafos vértice-transitivos, particiones generadoras en caminos y ciclos, ciclos hamiltonianos, longitudes prescritas, tolerancia a fallas.

**Clasificación Matemática de Materias 2020.** Primaria 05C38. Secundarias 05C25, 05C45, 05C70.

## 1. Introducción

Christofides, Hladký y Máthé demostraron que todo grafo vértice-transitivo conexo de densidad positiva fija contiene un ciclo hamiltoniano cuando su orden es suficientemente grande [2]. Sus Teoremas 8 y 25 proporcionan dos antecedentes directos: una partición invariante y un enlazamiento generador con extremos prescritos. Aquí se especifica cómo han de repartirse los vértices entre varios caminos y ciclos. Se eligen de antemano el orden de cada componente y los dos extremos de cada camino. A densidad fija pueden prescribirse así un número lineal de componentes, incluso de órdenes distintos.

En un grafo bipartito, los extremos de un camino determinan su contribución al balance entre las partes. Si ambos extremos están en la misma parte, el camino usa un vértice más de esa parte que de la otra. Si están en partes opuestas, usa el mismo número en ambas, como ocurre en todo ciclo. De ahí surgen dos condiciones: la paridad de cada camino y el balance total que dejan los vértices eliminados. Según el Teorema 2.1, estas condiciones bastan una vez alcanzado el orden mínimo que exige la densidad. Para medir las fallas elegimos primero una partición en bloques. Dentro de cada núcleo controlamos cuántas aristas pierde cada vértice; fuera de los núcleos contamos las aristas eliminadas. La misma partición sirve para todas las fallas y solicitudes admisibles.

La dependencia respecto de la densidad aparece en dos pasos. En el peor caso, cuando hay un solo núcleo, una muestra de orden $O(\alpha^{-4}\log(4/\alpha))$ ya hereda los recuentos de aristas y los grados que necesitamos. La escala mayor $O(\alpha^{-6})$ aparece al unir los pares prescritos dentro de la muestra y cubrir cada vértice aún sin usar. En la sección 8 hacemos la cuenta para cualquier número de núcleos. Mejorar solo la cota de muestreo dejaría este segundo requisito. La Proposición 2.3 da ejemplos que exigen un orden de componente mayor que $2/\alpha-2$ para $0<\alpha\le 2/5$. Entre estas dos cotas queda abierto el orden asintótico del umbral óptimo.

Lovász preguntó si todo grafo vértice-transitivo conexo admite un camino hamiltoniano. Para la longitud de un solo ciclo, las cotas $\Omega(n^{13/21})$ [11], $n^{2/3-o(1)}$ [12] y $n^{1-o(1)}$ precedieron a una cota lineal [14]. Li y Methuku [13] y, de manera independiente, Bucić, Christoph, Pokrovskiy y Steiner [32] obtuvieron la cota casi lineal. Para grafos de Cayley, después del teorema de hamiltonicidad de Bedert y sus coautores [10] se obtuvo una demostración con grado $C(\log n)^{13}/\log\log n$ [27]. Bradač, Bucić, Christoph, Hunter, Janzer, Müyesser y Sudakov anuncian una extensión polilogarítmica a los grafos vértice-transitivos en general [1]. Christoph, Hunter y Sudakov estudian la hamiltonicidad y prueban la existencia de ciclos casi generadores en [3]. En la sección 9.3 deducimos qué garantiza nuestro umbral de orden cuando se pide un único ciclo.

La expansión ofrece otra vía hacia la hamiltonicidad. Kühn, Osthus y Treglown la demuestran en expansores robustos de salida suficientemente grandes con semigrado mínimo lineal [17]. Draganić y sus coautores dan un criterio de expansión global [15], y Müyesser da uno espectral para grafos regulares [16]. En un grafo denso vértice-transitivo, la expansión necesaria para un enlazamiento puede estar confinada a bloques propios. Kühn, Lo, Osthus y Staden obtienen componentes robustas y resultados de enlazamiento generador en grafos densos regulares [18]. Gruslys y Letzter particionan grafos densos regulares en pocos ciclos [19]. El Teorema 2.1 prescribe los órdenes, los tipos de componentes y los extremos de cada camino, y usa todos los vértices restantes.

Dos resultados generadores exactos ayudan a situar las solicitudes que permitimos. DeBiasio prescribe los extremos, los órdenes y las orientaciones de caminos de un enlazamiento generador en un expansor robusto de salida [4, Teorema 1.5]. Sus parámetros satisfacen $k\le\beta^{-2}$ y $\min_i\ell_i\ge\beta^{-1}$. Wang, Wei y Yan prescriben raíces y longitudes de reemplazo en un digrafo con expansión robusta [9, Teorema 1.1]. Su formulación con un número lineal de caminos de reemplazo restringe el número total de vértices interiores asignados a caminos cortos [9, Teorema 4.2]. A densidad fija, el Teorema 2.1 permite un número lineal de caminos de órdenes prescritos acotados, incluso en anfitriones con varios bloques. La inyección de vértices de ramificación y las longitudes individuales de reemplazo del Teorema 2.2 también tienen un antecedente en el teorema de suma de grados para un grafo objetivo fijo de Coll, Magnant y Salehi Nowbandegani [22, Teorema 2]. Pavez-Signé encuentra subdivisiones generadoras de grafos objetivo regulares en anfitriones con grado mínimo asintóticamente igual a la mitad de su orden [20]. Cheng, Wang y Yan [30] estudian otras condiciones de grado para subdivisiones generadoras, y Wang y Wei [31] tratan el caso de las longitudes prescritas.

Sárközy y Selkow [21] obtienen distancias aproximadas en un ciclo hamiltoniano cuyo recorrido determina el orden de las marcas. Faudree y Gould [5] fijan exactamente las primeras $k-1$ distancias entre $k$ vértices dados. También Gould, Magnant y Salehi Nowbandegani [29, Teorema 5] y Cheng, Wang y Yan [28, Corolario 1.7] prescriben distancias exactas en un ciclo hamiltoniano bajo hipótesis de grado. El Corolario 2.4 permite distribuir las marcas en varios ciclos, elegir su orden cíclico en cada uno y fijar las distancias consecutivas. Esos ciclos y los caminos de extremos prescritos cubren, entre todos, los vértices que quedan.

La prueba del Teorema 2.1 parte de la estimación invariante de cortes del Apéndice A. La sección 3.3 muestra cómo la cota más fuerte de Christoph, Hunter y Sudakov [3] mejora la estimación local cuando hay varios bloques y deja el mismo exponente en el caso de un solo bloque. Proyectamos los bloques del recubrimiento bipartito doble sobre el anfitrión y acotamos el número de aristas en ciertos rectángulos. El Lema 5.1 traslada estas cotas a una muestra del tamaño requerido. El Lema 6.1 une los pares prescritos en la muestra y cubre todos los vértices aún sin usar. La sección 7 distribuye entre las componentes los vértices y las aristas entre bloques. En la sección 8 comprobamos que basta una sola elección de constantes.

## 2. Enunciados

Un anfitrión es un grafo finito simple conexo vértice-transitivo $G$ de orden $n$ y grado $d\ge\alpha n$, con $0<\alpha\le 1/2$. El *orden* cuenta vértices. La longitud de un camino, una longitud de reemplazo y una distancia a lo largo de un ciclo cuentan aristas. Las constantes son independientes de la densidad, el orden, el número de componentes y el grafo que se subdivide.

Una *partición admisible* de $V(G)$ satisface las condiciones siguientes.

1. Hay $1\le r\le2/\alpha$ bloques no vacíos. Todo automorfismo permuta los bloques, por lo que la transitividad les da el mismo orden.
2. Todos los bloques son de un mismo tipo. En el caso *ordinario*, el conjunto $E_0$ de aristas del núcleo comprende las aristas internas de los bloques. En el caso *emparejado*, cada bloque tiene dos celdas del mismo orden. Todo automorfismo lleva estas celdas a las dos celdas del bloque imagen y puede intercambiarlas. Las aristas del núcleo unen celdas opuestas de un mismo bloque.
3. Todo vértice tiene el mismo grado positivo $d_*\ge\alpha n/2$ en el núcleo. En un bloque ordinario, el grafo inducido es conexo y no bipartito. En un bloque emparejado, el subgrafo generador bipartito formado por las aristas del núcleo es conexo.

En la demostración se usa la partición concreta de la sección 3. Sus bloques en el recubrimiento satisfacen además la desigualdad de corte del Apéndice A. El ejemplo del prisma de dos cliques, después del Corolario 2.6, muestra por qué esa propiedad adicional no se deduce de las tres condiciones anteriores. Escribimos $E_1=E(G)\setminus E_0$. Para un conjunto $F$ de vértices eliminados y un conjunto $J\subseteq E(G)$ de aristas eliminadas, definimos

$$
 f=|F|,\qquad j_c=\Delta(J\cap E_0),\qquad j_q=|J\cap E_1|.
$$
El grado máximo de un conjunto vacío de aristas es cero. Si $G$ es bipartito, elegimos signos $\sigma(v)\in\{-1,1\}$ en sus dos partes y escribimos $\Delta_F=\sum_{v\notin F}\sigma(v)$.

**Teorema 2.1 (particiones generadoras exactas en caminos y ciclos).** Existen constantes absolutas $C,c>0$ con la siguiente propiedad. Sean
$$
 L=\lceil C\alpha^{-6}\rceil\ge 3,\qquad \varepsilon=c\alpha^3.
$$
Todo anfitrión de orden $n\ge L$ admite una partición admisible, elegida antes de las fallas y de las solicitudes, con la siguiente propiedad. Supongamos que $f+j_c+j_q\le\varepsilon n$. Para cada una de $t\ge1$ componentes se prescribe un camino o un ciclo de orden $\ell_i\ge L$, donde $\sum_i\ell_i=n-f$. Para cada camino se prescriben dos extremos distintos entre los vértices restantes, y los extremos de todos los caminos son distintos. Si $G$ es bipartito, se exigen las siguientes condiciones.

- Todo ciclo tiene orden par. Un camino tiene orden par si y solo si sus extremos tienen signos opuestos.
- La suma de los signos de todos los extremos prescritos es $2\Delta_F$.

Entonces los vértices restantes admiten una partición en los caminos y ciclos simples solicitados, usando aristas que permanecen en el grafo. En un grafo no bipartito, los órdenes y extremos pueden prescribirse sin restricciones de paridad o balance. En el caso bipartito, la necesidad de las condiciones se obtiene sumando los signos a lo largo de cada componente alternante.

Toda solicitud no vacía ya exige $n\ge n-f\ge L$. La cota explícita fija el orden del anfitrión a partir del cual se puede elegir la partición antes de conocer la solicitud.

**Teorema 2.2 (subdivisiones generadoras con raíces prescritas).** Usamos la partición del Teorema 2.1. Sea $H$ un grafo finito simple con al menos una arista y sea $\varphi$ una inyección de sus vértices en $V(G)\setminus F$. Supongamos que $f+|V(H)|+j_c+j_q\le\varepsilon n$ y que se prescribe una longitud $\lambda_e\ge L+1$ para cada $e\in E(H)$, de modo que
$$
 \sum_{e\in E(H)}(\lambda_e-1)=n-f-|V(H)|.
$$
Si el anfitrión es bipartito, exigimos que $\lambda_{uv}$ sea par si y solo si las raíces $\varphi(u)$ y $\varphi(v)$ tienen el mismo signo, y que
$$
 \sum_{v\in V(H)}(\deg_H(v)-2)\,\sigma(\varphi(v))=-2\Delta_F.
$$
Entonces el grafo restante contiene una subdivisión generadora de $H$ con estas raíces y longitudes de reemplazo. Se incluyen las raíces aisladas. Las constantes y la partición preseleccionada son las del Teorema 2.1.

**Proposición 2.3 (obstrucción para órdenes pequeños).** Fijemos $0<\alpha\le2/5$ y un entero $L_0\le2/\alpha-2$. Hay anfitriones no bipartitos arbitrariamente grandes de densidad al menos $\alpha$ para los cuales falla la siguiente solicitud. Se pide un camino entre dos vértices dados y un ciclo que cubra los vértices restantes. Ambos órdenes prescritos son de al menos $L_0$ y no hay fallas.

**Corolario 2.4 (ciclos marcados con distancias exactas).** Usamos las constantes y la partición del Teorema 2.1. Para cada ciclo $i$ que llevará marcas, se prescriben $k_i\ge1$ vértices distintos entre los restantes, $w_1,\ldots,w_{k_i}$, en un orden cíclico dado. Todas las marcas y todos los extremos de caminos son distintos en la solicitud. En cada ciclo marcado se prescriben distancias $g_1,\ldots,g_{k_i}\ge L$, medidas en aristas, cuya suma es el orden del ciclo. En un anfitrión bipartito, $g_j$ debe ser par si y solo si $w_j$ y $w_{j+1}$ pertenecen a la misma parte, con índices cíclicos. Se conservan las condiciones sobre los caminos y los ciclos sin marcas. Una sola partición generadora realiza todas las solicitudes y distancias. Si hay una sola marca, la distancia corresponde a la vuelta completa. Las fallas se miden respecto de la partición preseleccionada del Teorema 2.1.

**Corolario 2.5 (hamiltonicidad).** Existe una constante absoluta $A>0$ tal que todo grafo conexo vértice-transitivo de orden positivo $n$ y grado $d\ge A n^{5/6}$ tiene un ciclo hamiltoniano.

### 2.1. Consecuencias inmediatas

**Corolario 2.6 (recuento de todas las aristas eliminadas).** En el Teorema 2.1 y el Corolario 2.4 basta suponer que $|F|+|J|\le\varepsilon n$. Para el Teorema 2.2, la condición correspondiente es $|F|+|V(H)|+|J|\le\varepsilon n$. Ambas se pueden comprobar sin conocer la partición.

*Demostración.* Escribimos $J_0=J\cap E_0$ y $J_1=J\cap E_1$. Las aristas que inciden en un vértice fijo son elementos distintos de $J_0$, de modo que $\Delta(J_0)+|J_1|\le|J_0|+|J_1|=|J|$. Al sustituir esta cota, se obtiene el presupuesto correspondiente con la misma constante. $\square$

Una cota para el grado máximo de *todas* las aristas eliminadas se comporta de otro modo. Tomemos dos cliques de orden $m\ge3$ y unamos los vértices correspondientes mediante un emparejamiento perfecto. El grafo vértice-transitivo $K_m\square K_2$ resultante tiene grado $m$ y $2m$ vértices. Eliminar el emparejamiento cuesta una arista por vértice, pero separa las dos cliques. Un teorema de enlazamiento debe por tanto controlar la pérdida total en las conexiones dispersas entre partes densas.

**Corolario 2.7 (caminos generadores con extremos prescritos).** Bajo la hipótesis de fallas del Teorema 2.1, sean $a,b$ dos vértices distintos que permanecen en el grafo y supongamos que $n-f\ge L$. En un anfitrión no bipartito hay un camino generador de $a,b$ en el grafo restante. En un anfitrión bipartito existe si y solo si $\sigma(a)+\sigma(b)=2\Delta_F$. En particular, cuando las dos partes restantes tienen el mismo tamaño, todo par de vértices de partes opuestas puede ser el par de extremos de un camino hamiltoniano.

*Demostración.* Solicitamos un solo camino de orden $n-f$. La suma de signos da la condición sobre los extremos. La diferencia de los tamaños de las partes restantes tiene la misma paridad que su suma. Si los extremos tienen signos opuestos, la diferencia es cero y el orden solicitado es par. Si tienen el mismo signo, la diferencia es $1$ o $-1$ y el orden es impar. El camino tiene así la paridad requerida. Recíprocamente, al sumar los signos a lo largo de un camino alternante se obtiene la identidad enunciada. $\square$

**Corolario 2.8 (factores de ciclos de órdenes prescritos).** Bajo la misma hipótesis de fallas, sean $\ell_1,\ldots,\ell_k\ge L$, con $k\ge1$ y $\sum_i\ell_i=n-f$. En un anfitrión no bipartito hay un $2$-factor con ciclos de órdenes $\ell_1,\ldots,\ell_k$. En un anfitrión bipartito existe si y solo si todos los órdenes son pares y las partes restantes tienen el mismo tamaño.

*Demostración.* Solicitamos un ciclo de cada orden. Al no haber extremos, en el caso bipartito la condición de suma de signos es $0=2\Delta_F$. Cada ciclo par usa tantos vértices de una parte como de la otra, lo que prueba también la necesidad. $\square$

### 2.2. Notación para la demostración

| Parte de la demostración | Símbolos | Significado |
|---|---|---|
| Núcleos y restricciones (§§3–4) | $r,\ d_*,\ m$ | Número de bloques proyectados, grado en el núcleo y orden de un lado del bloque o conjunto disponible. |
| Muestreo (§5 y Apéndice B) | $s,\ k_{\mathrm{w}},\ w_B(x)$ | Tamaño de la muestra, número de extracciones en una tupla testigo y masa normalizada de la fila de $x$ hacia un conjunto de prueba $B$. |
| Enlazamiento local (§6) | $\beta,\ p,\ \Lambda$ | Densidad del rectángulo, número de pares de extremos prescritos y escala del orden de un lado en el Lema 6.1. |
| Conexiones (§7) | $i,\ b,\ h_{i,b}$ | Índices de componente y bloque, y exceso exigido de vértices positivos sobre negativos en esa capa y ese bloque. |
| Distribución (§§7.4–7.5) | $H_b^\pm,\ T_{i,b},\ s_{i,b}$ | Totales de excesos positivos y negativos, número de pares emparejados que contienen terminales y cupo de pares intactos libres. |
| Ciclos marcados (§9.2) | $k_i,\ k_{\mathrm{tot}}$ | Número de marcas en el ciclo $i$ y total de marcas en los ciclos. |

## 3. Núcleos invariantes y cotas para rectángulos

Para elegir la partición del anfitrión formamos el recubrimiento bipartito doble $\widetilde G$ de $G$. Sus vértices son $(v,0)$ y $(v,1)$ para $v\in V(G)$, y sus aristas unen $(u,0)$ con $(v,1)$ siempre que $uv\in E(G)$. Primero encontramos bloques inducidos en $\widetilde G$ con grado interno grande y una cota inferior para el número de aristas que cruzan un corte. La proyección de esos bloques sobre $G$ determina la partición respecto de la cual se miden las fallas. La misma cota de corte permite estimar los rectángulos que se usan para construir caminos dentro de cada bloque.

### 3.1. Una cota de corte en el recubrimiento doble

Christoph, Hunter y Sudakov [3, Lema 5.1] demuestran el siguiente teorema de partición invariante. En un grafo vértice-transitivo regular de grado $d$, para todo $0<\varepsilon_{\rm cut}\le1/4$ fijo, se pueden particionar los vértices en bloques inducidos de grado interno $d_*\ge(1-\varepsilon_{\rm cut})d$. Todo automorfismo preserva la partición. Para cada bloque $B$ y cada $S\subseteq B$ con $|S|\le |B|/2$, la frontera interna de aristas tiene tamaño al menos $\min\{d|S|/4,\varepsilon_{\rm cut} d^2/10\}$. Con $\varepsilon_{\rm cut}=1/8$ esto implica
$$
 e_B(S,B\setminus S)\ \ge\ \frac d{80}\min\{d_*,|S|,|B\setminus S|\}.
$$
Si el recubrimiento no es conexo, sus componentes conexas son isomorfas. Aplicamos el teorema a una componente y transportamos la partición a las demás. La invariancia por automorfismos de la primera componente hace que la partición transportada sea independiente del isomorfismo elegido.

El Apéndice A da una construcción directa con una constante de corte menor. En adelante usamos sus parámetros, que mantienen explícita la dependencia respecto del número de bloques.

### 3.2. Proyección de los bloques al anfitrión

La Figura 1 muestra las dos posibilidades para un bloque del recubrimiento bajo la involución que intercambia las hojas.

Aplicamos la construcción del Apéndice A a $\widetilde G$ con $M=2n$, $\alpha_0=\min\{d/n,1/2\}$ y $a_0=\alpha_0/2$. Los levantamientos de los automorfismos de $G$, junto con el intercambio de hojas $\iota(v,j)=(v,1-j)$, actúan transitivamente. Dos bloques del recubrimiento con proyecciones superpuestas coinciden o son intercambiados por $\iota$. En efecto, cada vértice del anfitrión tiene solo dos levantamientos. Como $\iota$ conmuta con este grupo transitivo, la misma alternativa se cumple para todos los bloques.

| Tipo de bloque en el anfitrión | Bloques del recubrimiento sobre él | Aristas del núcleo en $G$ | Tamaño $m$ de un lado del bloque del recubrimiento |
|---|---|---|---|
| Ordinario | Un bloque fijado por $\iota$ | Todas las aristas del bloque inducido | $n/r$ |
| Emparejado | Dos bloques intercambiados por $\iota$ | Las aristas que unen las dos celdas | $n/(2r)$ |

Aquí $r$ es el número de bloques en el anfitrión. En el caso ordinario, el bloque del recubrimiento es el recubrimiento doble completo del grafo inducido. El recubrimiento doble de un grafo bipartito de grado positivo no es conexo, por lo que un bloque ordinario solo puede aparecer en un anfitrión no bipartito. En el caso emparejado, cada bloque del recubrimiento contiene un levantamiento por cada vértice de su proyección. La coordenada de hoja separa la proyección en dos celdas. El grafo entre ellas es conexo y regular de grado positivo, así que las celdas tienen el mismo orden. Al elegir el otro bloque del recubrimiento se intercambian sus nombres. Los automorfismos del anfitrión preservan los pares de celdas y actúan transitivamente sobre la familia de celdas finas.

Esto explica la condición de conectividad de la sección 2. En un bloque ordinario, un paseo que parte de una hoja cambia de hoja si y solo si su longitud es impar. Si el recubrimiento es conexo, las proyecciones de sus paseos conectan el bloque, y un paseo entre los dos levantamientos de un vértice se proyecta a un paseo cerrado impar. Recíprocamente, en un bloque conexo no bipartito, desde cualquier vértice podemos ir a un ciclo impar, recorrerlo y volver. Insertar este paseo cerrado invierte la paridad de un paseo hacia cualquier destino, de modo que se alcanza cualquiera de sus dos levantamientos. En un bloque emparejado con celdas $U,V$, la proyección desde $(U,0)\cup(V,1)$ es un isomorfismo sobre el núcleo formado por las aristas cruzadas. El intercambio de hojas da el mismo isomorfismo para el otro levantamiento.

![Intercambio de hojas en dos recubrimientos bipartitos dobles. El subíndice en $v_j$ identifica la hoja. En el recubrimiento de $C_3$, la involución intercambia los dos levantamientos de cada vértice en un solo ciclo de longitud $6$. En el recubrimiento de $C_4$ intercambia dos ciclos de longitud $4$. Las flechas discontinuas indican la acción de la involución.](figures/fig-cores-es.png)

Escribimos $d_*=d_R$. El número de bloques del recubrimiento es $R=r$ en el caso ordinario y $R=2r$ en el emparejado. El grado que se conserva es al menos $d-\alpha_0 n/8$ y a lo sumo $d\le2\alpha_0 n$. Por tanto,
$$
 r\le\frac{2}{\alpha_0},\qquad
 \frac{\alpha_0 n}{2}\le d_*\le2\alpha_0n,\qquad
 h_R\ge c_0\frac{\alpha_0n}{\sqrt r}
$$
para una constante absoluta $c_0>0$. La partición queda construida antes de especificar los vértices, las aristas o los extremos.

### 3.3. Del corte al rectángulo

Tomemos uno de los bloques bipartitos regulares del recubrimiento, con $m$ vértices fila y $m$ vértices columna. Para un conjunto de filas $X$ y uno de columnas $Y$, pongamos $T=X\cup(\mathrm{columns}\setminus Y)$. La regularidad da la identidad
$$
 2e(X,Y)=e(T,T^{\mathrm c})-d_*(m-|X|-|Y|).
$$
Escribimos $a=d_*/m$ y $\tau=a/K$, para una constante absoluta $K$ suficientemente grande. Cuando $\tau m\le |X|\le(1-\tau)m$, ambos lados del corte $T$ tienen tamaño al menos $\tau m$, al igual que $d_*$. Si además $|X|+|Y|\ge(1-g)m$ y $g\le h_R\tau/(2d_*)$, la identidad da
$$
 e(X,Y)\ge\frac{h_R\tau m}{4}.
$$
El mismo argumento intercambia filas y columnas. Denotamos por $R(g,\beta,\tau)$ esta afirmación en ambos sentidos, con cota inferior $\beta m^2$. Las estimaciones de grado y la cota de corte permiten elegir constantes absolutas con
$$
 \begin{aligned}
 g&\asymp\alpha_0\sqrt r,& \beta&\asymp\alpha_0^2r^{3/2},&
 \gamma&\asymp\alpha_0r,& a_+&\asymp\alpha_0r,\\
 g^2&\le\beta\le g\le\tau,&
 \gamma m&\le d_*\le a_+m,& a_+&\le1.
 \end{aligned}
$$
Elegimos primero las constantes de $\tau,\gamma$ y dejamos margen para las pérdidas fijas de los argumentos posteriores. Para $g=c_1\alpha_0\sqrt r$ y $\beta=c_2\alpha_0^2r^{3/2}$, reducimos $c_1$ y tomamos $c_1^2\le c_2$ suficientemente pequeño para obtener la cota del rectángulo y $\beta\le g$. Esto es posible porque $\alpha_0r\le2$. Acotamos por uno la fracción superior de grado $a_+$. Las estimaciones se obtienen con $\alpha_0$. A la densidad declarada $\alpha\le\alpha_0$, el umbral de orden solo puede aumentar y el número de fallas permitido solo puede disminuir. El grado conservado es al menos $d-\alpha_0 n/8\ge\alpha n/2$, por lo que $r\le2/\alpha$.

La cota de corte más fuerte $h=d/80$ de [3, Lema 5.1] permite tomar $g\asymp\alpha_0r$ y $\beta\asymp(\alpha_0r)^2$ en la misma identidad. Esto da un tamaño de muestra de orden $(\alpha_0r)^{-4}\log(2+1/(\alpha_0r))$ y un umbral de enlazamiento local de orden $(\alpha_0r)^{-6}$. La mayor cota global sigue ocurriendo en $r=1$ y tiene orden $\alpha^{-6}$. Usamos en todo el argumento los parámetros de la construcción directa.

**Observación 3.1 (ajuste de las cotas para rectángulos con un solo bloque).** Sea $q\ge5$ un primo impar y reemplacemos cada vértice de $C_q$ por una fibra independiente de $s\ge2$ vértices, uniendo por completo las fibras consecutivas. Consideremos una partición gruesa invariante por automorfismos y de grado interno positivo. Cada bloque intersecta dos fibras. Una permutación dentro de cualquiera de ellas fija un vértice del bloque en la otra fibra, por lo que preserva el bloque. Así, cada bloque es una unión de fibras completas. La partición resultante de las fibras es invariante por la rotación cíclica de orden primo. Un bloque no trivial contiene al menos dos fibras, luego las contiene todas. Tampoco se puede dividir este bloque grueso en dos celdas finas. La rotación de orden impar fija ambas celdas como conjuntos, y cada permutación interna de una fibra fija un vértice fuera de ella, así que no puede intercambiar las celdas. Estos automorfismos generan un grupo transitivo.

Por tanto, el recubrimiento es una expansión de $C_{2q}$ con un bloque ordinario y lados de tamaño $m=qs$. Tomemos como $T$ un conjunto de $q-1$ fibras consecutivas del recubrimiento. Contiene el mismo número de fibras fila y columna, y solo sus dos bordes extremos cruzan el corte. En la identidad del rectángulo, esto da $|X|+|Y|=m$ y $e(X,Y)=s^2$, con $X$ en la ventana intermedia. Se deduce que $\beta\le1/q^2=\alpha^2/4$, donde $\alpha=2/q$. Para acotar la ganancia, tomemos $X$ formado en una hoja por $(q-1)/2$ fibras consecutivas del anfitrión. Su vecindad tiene exactamente dos fibras más que $X$, pues es la unión de los dos desplazamientos adyacentes. Si $Y$ es el complemento de esa vecindad, tenemos $e(X,Y)=0$ y $|X|+|Y|=(1-2/q)m$. Una densidad positiva en el rectángulo exige entonces $g<2/q$. Los ejemplos dan los órdenes de ambos parámetros cuando $r=1$.

## 4. Del núcleo a la muestra y de vuelta

Al asignar una componente a un bloque cambiamos dos veces el conjunto de vértices. Primero restringimos el núcleo a un conjunto de vértices libres o de pares emparejados intactos. Después de muestrear ese conjunto reincorporamos los vértices que ya estaban asignados a la componente, incluidos sus terminales. Las cotas siguientes miden cuánto se conserva de la cota del rectángulo en cada operación.

### 4.1. Restricción al conjunto libre

Eliminar aristas defectuosas del núcleo cuesta a lo sumo $j_c m$ incidencias en un rectángulo y $j_c$ vecinos por vértice. Si la población consta de pares intactos, las proyecciones del emparejamiento perfecto original a cada lado son biyecciones. Usamos una proyección para las filas y la otra para las columnas. Omitir la diagonal para obtener un digrafo sin lazos cuesta a lo sumo una incidencia adicional por fila. Restringirse a pares intactos equivale entonces a aplicar dos inyecciones desde *un solo* conjunto de índices, aunque sus imágenes estén en lados distintos del grafo.

Supongamos que el lado restringido tiene tamaño $m'\ge(1-g/4)m$. Un conjunto de filas en la nueva ventana intermedia de parámetro $2\tau$ pertenece a la ventana anterior, y
$$
 (1-g/2)m'\ \ge\ (1-g)m .
$$
Así, cuando $j_c/m+1/m\le\beta/2$, cada rectángulo de prueba nuevo conserva al menos $(\beta/2)m'^2$ incidencias en ambas orientaciones. Esto da $R(g/2,\beta/2,2\tau)$. Cada grado inferior es al menos $\gamma m-j_c-(m-m')-1$ y los grados superiores solo pueden disminuir. Para un vértice prescrito fuera del conjunto, su grado hacia el lado proyectado correspondiente satisface la misma cota. La última unidad solo se necesita al omitir la diagonal.

### 4.2. Reincorporación de los vértices asignados

Sea $s$ el tamaño de cada lado de una muestra balanceada. Añadimos a lo sumo $\zeta s$ vértices asignados a cada lado y suponemos que, tras el ajuste de la sección 7.6 en el caso emparejado, ambos lados tienen tamaño $s'\le(1+\zeta)s$. Intersectamos un nuevo rectángulo de prueba con la muestra original. El tamaño del conjunto de filas disminuye a lo sumo en $\zeta s$, y la suma de los tamaños de los dos conjuntos disminuye a lo sumo en $2\zeta s$. Para $\zeta\le g/8$, la nueva ventana intermedia $2\tau$ y la nueva ganancia $g/2$ dan una prueba válida en la muestra anterior. Solo sus aristas ya aportan $\beta s^2\ge(\beta/2)s'^2$, pues $\zeta\le 1/8$.

Los vértices muestreados conservan sus vecinos de la muestra. La estimación de grado de la sección 5 da a cada vértice prescrito un grado comparable a $\gamma s$ en la muestra. Al reincorporar los vértices asignados, cada grado aumenta a lo sumo en $\zeta s$. En un bloque emparejado primero desplazamos ciertos extremos del mismo lado al lado opuesto, como se describe en la sección 7. Solo se retiran extremos asignados, de modo que la muestra se conserva entera. En un bloque ordinario, ambos conjuntos de índices ya representan los mismos vértices.

### 4.3. Cambios de parámetros en un bloque

Normalizamos cada cota por el tamaño del lado *actual*. Escribimos $(g_0,\beta_0,\tau_0,\gamma_0,a_+)$ para los parámetros del núcleo de la sección 3. Las dos primeras coordenadas son cotas inferiores de la ganancia y de la densidad de aristas de un rectángulo, $\tau_0$ fija su ventana intermedia y $\gamma_0,a_+$ son las fracciones inferior y superior del grado. Las elecciones siguientes bastan en ambas orientaciones. Si la fracción superior del grado excede uno, podemos reemplazarla por uno.

| Etapa | Ganancia y densidad del rectángulo | Umbral de la ventana | Fracciones inferior y superior del grado |
|---|---|---|---|
| Núcleo de lado $m$ | $g_0,\ \beta_0$ | $\tau_0$ | $\gamma_0,\ a_+$ |
| Conjunto libre de lado $m'$ | $g_0/2,\ \beta_0/2$ | $2\tau_0$ | $\gamma_0/2,\ 2a_+$ |
| Muestra de lado $s$ | $g_0/4,\ \beta_0/128$ | $4\tau_0$ | $\gamma_0/4,\ 3a_+$ |
| Tras reincorporar los vértices asignados | $g_0/8,\ \beta_0/256$ | $8\tau_0$ | $\gamma_0/8,\ 4a_+$ |
| Una identificación o restricción inducida, a partir de $(g,\beta,\tau,\gamma,a)$ | $g/2,\ \beta/2$ | $2\tau$ | $\gamma/2,\ \min(1,2a)$ |

Para el conjunto libre se aplica la sección 4.1 si la fracción perdida $(m-m')/m$ no supera ni $g_0/4$ ni $(j_c+1)/m\le\beta_0/2$. Estas pérdidas también implican $j_c+(m-m')+1\le\gamma_0m/2$, con el margen que se elige más adelante entre $\tau_0$ y $\gamma_0$. Dado que $m'\ge m/2$, el grado superior es a lo sumo $2a_+m'$. Tanto los vértices de la muestra como los que se asignarán más adelante satisfacen la estimación de la sección 5.2, con media inferior $\gamma_0/2$ y superior $2a_+$. Tienen por tanto grado al menos $\gamma_0s/4$ y a lo sumo $(2a_++\gamma_0/2)s\le3a_+s$. El Lema 5.1 da los tres parámetros restantes de la muestra.

Para la fila siguiente, sea $\zeta s$ una cota para el número de vértices añadidos por lado y exijamos $\zeta\le g_0/32$, un octavo de la ganancia de la muestra. El argumento de intersección de la sección 4.2 da la cota indicada para el rectángulo. Cada vértice conservado de la muestra y cada vértice añadido tiene al menos $\gamma_0s/4$ vecinos en la muestra. El orden final de un lado es a lo sumo $(1+\zeta)s$, y la adición aumenta cada grado a lo sumo en $\zeta s\le a_+s$. Se obtienen así las cotas de grado de la tabla. Si una capa emparejada tiene lados desiguales, los cambios de extremos de la sección 7.6 eliminan solo vértices asignados antes de aplicar esta fila. La sección 8.1 verifica los presupuestos del conjunto libre y de adición.

La última fila es la estimación de la sección 6.1. El orden del lado pasa de $u$ a $u'\ge(1-g/4)u$, y omitir la diagonal cuesta a lo sumo $u'$ incidencias. La misma estimación se aplica al grafo residual tras quitar los vértices de las escaleras. Elegimos la ventana inicial para que $\gamma_0/\tau_0\ge2^{18}$. Al entrar al Lema 6.1, la razón es entonces al menos $2^{18}/64=4096$. Cada uso de la última fila divide esa razón a lo sumo por cuatro. La identificación por emparejamiento bipartito y las dos identificaciones sucesivas para los extremos prescritos usan a lo sumo tres pasos de este tipo, de modo que queda una razón de al menos $64$. La restricción para evitar vértices con caminos cortos o para construir el factor residual dentro del argumento hamiltoniano cuesta a lo sumo un paso adicional en cada rama, y queda al menos $16$. Cada una de estas operaciones cambia el umbral de orden del lado y la capacidad de pares solo por factores absolutos. En efecto, la expresión $\gamma^{-2}g^{-3}(a/\beta+\log(2/(\gamma\beta g)))$ cambia a lo sumo por un factor absoluto cuando sus cinco argumentos cambian por los factores indicados en una fila, y $u'\ge u/2$ en una restricción. Para la muestra, la sección 5.4 da directamente el orden necesario.

## 5. Muestreo simultáneo con tamaños exactos

Una componente puede necesitar un número distinto de vértices de cada bloque. Primero mostramos que una muestra de tamaño dado hereda las cotas de rectángulo y grado, aun si debe contener un vértice prescrito. Después usamos esta estimación condicional para particionar toda una población en muestras de tamaños desiguales que satisfacen esas cotas. El condicionamiento controla la dependencia entre grupos que compiten por un mismo vértice.

### 5.1. Herencia de las cotas para rectángulos

Sea $D\colon V\times V\to[0,1]$, donde $|V|=m$, y escribamos $D(X,Y)=\sum_{x\in X,\,y\in Y}D(x,y)$. En esta sección, $\operatorname{RECT}(g,\beta,\tau)$ denota la desigualdad unilateral
$$
D(X,Y)\ge\beta m^2
\quad\text{whenever}\quad
\tau m\le |X|\le(1-\tau)m,\qquad |X|+|Y|\ge(1-g)m.
$$

**Lema 5.1 (muestreo de una cota de rectángulo).** Supongamos que $D$ satisface $\operatorname{RECT}(g,\beta,\tau)$, donde $0<\beta\le g\le\tau<1/4$ y $\beta,g\le1/8$. Pongamos $h=\min\{g^2,\beta\}$. Existen constantes absolutas $C,c>0$ tales que, siempre que
$$
m\ge s\ge C\,\frac{\log(2/(\beta g))}{\beta h},
$$
la restricción de $D$ a un subconjunto uniforme $W$ de $s$ elementos satisface $\operatorname{RECT}(g/2,\beta/64,2\tau)$ con probabilidad de al menos $1-\exp(-chs)$. La misma estimación vale condicionada a que $W$ contenga un vértice dado. Si $D$ y $D^{\mathsf T}$ satisfacen la hipótesis, ambas conclusiones se cumplen en la misma muestra, ajustando $C$ y $c$. Se pueden identificar las filas y las columnas mediante cualquier biyección fija.

*Demostración.* Fijamos un orden en $V$ para resolver empates. Codificamos cada posible obstrucción $(X,Y)$, con $\varnothing\ne X,Y\subseteq W$, mediante una tupla corta y dos posiciones en la muestra. Para $y\in V$, sea $p_y$ el promedio de $D(x,y)$ sobre $x\in X$. Hacemos $k_{\mathrm{w}}=\lceil256/\beta\rceil$ extracciones uniformes e independientes de $X$, y sea $f_y$ el promedio correspondiente. Como $D(x,y)\in[0,1]$, tenemos $\operatorname{Var}(f_y)\le p_y/k_{\mathrm{w}}$. Si $p_y>0$, tanto $(f_y-2p_y)_+$ como $(p_y-2f_y)_+$ son a lo sumo $(f_y-p_y)^2/p_y$. Ambas cantidades son cero si $p_y=0$. Podemos por tanto fijar una tupla para la cual
$$
\sum_{y\in W}\bigl[(f_y-2p_y)_++(p_y-2f_y)_+\bigr]\le 2s/k_{\mathrm{w}}.
$$
Sea $Y'$ el conjunto de los $|Y|$ elementos de $W$ con menor valor de $f_y$. A partir de $\sum_{y\in Y'} f_y\le \sum_{y\in Y} f_y$ y las dos cotas de error obtenemos
$$
\frac{D(X,Y')}{s^2}\le \frac{4D(X,Y)}{s^2}+\frac{4}{k_{\mathrm{w}}}.
$$
Ordenamos toda la población según $f_y$. Sea $B$ el segmento inicial que termina en el último elemento de $Y'$, de modo que $W\cap B=Y'$. Luego ponemos $w_B(x)=D(\{x\},B)/m$ y ordenamos $V$ según $w_B(x)$. Sea $A$ el segmento inicial que termina en el elemento de la muestra de posición $|X|$ en este orden. Entre todos los subconjuntos de $|X|$ elementos de $W$, el conjunto $A\cap W$ minimiza la suma de $w_B(x)$. La tupla y los dos elementos de frontera determinan $A$ y $B$ en toda la población.

Comparamos los tamaños de estos dos segmentos iniciales en la muestra y en la población, y estimamos la masa de su rectángulo. Pongamos $\delta=\beta/64$. Salvo en un evento de probabilidad a lo sumo $\exp(-chs)$, las estimaciones siguientes valen simultáneamente para todas las codificaciones anteriores.
$$
 \begin{aligned}
 \left|\frac{|A\cap W|}{s}-\frac{|A|}{m}\right|,
 \ \left|\frac{|B\cap W|}{s}-\frac{|B|}{m}\right|&\le g/8,\\
 w_B(x)&\le 2D(\{x\},B\cap W)/s+\delta \quad (x\in W),\\
 D(A,B)/m^2&\le (2/s)\sum_{x\in A\cap W}w_B(x)+\delta.
 \end{aligned}
$$
Las mismas cotas valen condicionadas a que un vértice prescrito pertenezca a la muestra. El Apéndice B las demuestra condicionando por la tupla y las dos posiciones de frontera antes de aplicar concentración sin reemplazo.

Supongamos ahora que $(X,Y)$ viola la cota de rectángulo afirmada en $W$. Ambos conjuntos son no vacíos porque $g\le\tau$. Dado que $|A\cap W|=|X|$ y $|B\cap W|=|Y|$, las dos estimaciones de tamaño dan
$$
\tau\le |A|/m\le1-\tau,\qquad (|A|+|B|)/m\ge1-3g/4.
$$
La propiedad minimizante de $A\cap W$ y las estimaciones de masa dan
$$
\begin{aligned}
D(A,B)/m^2
&\le \frac2s\sum_{x\in X}w_B(x)+\delta\\
&\le 4D(X,Y')/s^2+3\delta\\
&\le 16D(X,Y)/s^2+16/k_{\mathrm{w}}+3\delta\\
&< (1/4+1/16+3/64)\beta<\beta.
\end{aligned}
$$
Esto contradice $\operatorname{RECT}(g,\beta,\tau)$. El argumento usó la misma muestra en ambos lados y permitió superposición arbitraria de $X$ y $Y$. Una cota de unión para $D$ y $D^{\mathsf T}$ da la última afirmación. $\square$

### 5.2. Grados de vértices muestreados y extremos prescritos

Supongamos que los indicadores de vecinos entrantes y salientes en la población libre tienen medias en $[a,Ka]$ para cada vértice elegible en la muestra y cada extremo prescrito fuera de ella asignado al grupo, donde $K\ge1$ es fijo. Condicionar por un elemento prescrito y por la identidad de un vértice muestreado fija a lo sumo dos posiciones. La estimación aditiva anterior con error $a/2$ sitúa cada grado muestral en $[as/2,(K+1)as]$ con probabilidad de falla a lo sumo $2\exp(-c_3a^2s)$ para $s\ge C/a$. Si la población consta de pares emparejados, aplicamos la misma estimación al indicador en el lado correspondiente. Ambas proyecciones de los pares son biyecciones.

Supongamos que hay a lo sumo $K_0s$ extremos prescritos fuera de la muestra. Una cota de unión sobre esos extremos, los vértices muestreados y ambas orientaciones da las estimaciones simultáneas de grado y rectángulo con probabilidad de falla a lo sumo
$$
\exp\bigl(-c_4\min\{g^2,\beta,a^2\}s\bigr).
$$
Para los parámetros del núcleo, $K,K_0$ son fijos y $g=O(a)$, de modo que el umbral del rectángulo absorbe el factor $O((1+K_0)s)$. En general basta exigir también $s\ge Ca^{-2}\log(2(1+K_0)/a)$. La distribución fija los extremos externos antes de tomar la muestra, por lo que el evento de falla de un grupo depende solo de su subconjunto, sin importar el orden.

### 5.3. Muestras simultáneas de tamaños prescritos

Sean $s_1,\ldots,s_k$ con suma $m$. Para cada $i$, sea $B_i$ un evento desfavorable para un subconjunto uniforme de $s_i$ elementos. Supongamos que su probabilidad, sin condicionar y condicionada a que contenga cualquier valor dado, es a lo sumo $\exp(-\kappa s_i)$, donde $0<\kappa\le1$. Si
$$
s_i\ge (2/\kappa)\log(8/\kappa)\qquad (1\le i\le k),
$$
existe una partición de la población en grupos de los tamaños prescritos en que todos evitan su evento desfavorable.

Para demostrarlo elegimos una biyección uniforme de las $m$ posiciones de los grupos a la población. Cada asignación ordenada desfavorable en todas las posiciones de un grupo define un evento canónico $E$. Las asignaciones distintas del mismo grupo son disjuntas. El grafo de conflictos de las inyecciones parciales es un grafo de dependencia negativa [8, Teorema 1]. Unimos también todos los eventos que comparten una posición o un valor. La dependencia negativa se conserva, porque cualquier conjunto de no vecinos en el grafo ampliado era ya un conjunto de no vecinos en el original.

Para $E$ en el grupo $i$, pongamos $x_E=\exp(\kappa s_i/2)\Pr(E)$ y $U=\exp(-\kappa\min_i s_i/2)$. El peso total incidente en una posición es a lo sumo $U$. Para un valor $v$ de la población, la suma correspondiente es a lo sumo
$$
\sum_i \exp(\kappa s_i/2)\Pr(B_i\mid v\in W_i)\frac{s_i}{m}\le U,
$$
donde $W_i$ es la muestra del grupo $i$ y $\Pr(v\in W_i)=s_i/m$. Así, $x_E\le U\le1/2$, y el peso total de los vecinos de $E$ es a lo sumo $2s_iU$. El producto de sus factores $1-x$ es al menos $\exp(-4s_iU)$. Como $4U\le\kappa/2$, tenemos $\Pr(E)\le x_E\prod_{E'\sim E}(1-x_{E'})$. El lema local asimétrico [8, Lema 3] da probabilidad positiva de evitar todas las asignaciones desfavorables. La estimación vale para cualquier número de grupos. La aplicamos por separado en poblaciones libres distintas.

### 5.4. Tamaños de muestra para los núcleos

Para $g\asymp\alpha\sqrt r$, $\beta\asymp\alpha^2r^{3/2}$, $a\asymp\alpha r$ y $g^2\le\beta$, todos los requisitos anteriores de tamaño de muestra se deducen de
$$
s\ge S=C\alpha^{-4}r^{-5/2}\log(4/\alpha).
$$
En efecto, se puede tomar $\kappa\ge c g^2$ y el umbral del rectángulo domina $\kappa^{-1}\log(8/\kappa)$. Para $0<\alpha\le1/2$ y $r\ge1$ se tiene $S\le C'\alpha^{-6}/r$. Por tanto, basta una muestra libre de tamaño al menos $\ell_i/(16r)$ siempre que $\ell_i\ge C''\alpha^{-6}$.

## 6. Enlazamiento local generador a partir de rectángulos en ambos sentidos

En esta sección, $\beta$ denota la densidad del rectángulo y $a$ la fracción superior del grado del grafo actual. Sea $R(g,\beta,\tau)$ la condición $\operatorname{RECT}(g,\beta,\tau)$ para una matriz de incidencia cuadrada de lado $m$ y para su transpuesta. En un digrafo las filas representan los orígenes de los arcos y las columnas sus destinos. Permitimos a lo sumo un arco en cada dirección entre dos vértices distintos.

**Lema 6.1 (enlazamiento local generador).** Supongamos que
$$
0<\beta\le g\le \tau\le\gamma/4096,\qquad \gamma\le a\le1,\qquad
\Lambda=\gamma^{-2}g^{-3}\left(\frac{a}{\beta}+\log\frac2{\gamma \beta g}\right).
$$
Existen constantes absolutas $C,c>0$ para las cuales valen las afirmaciones siguientes si $m\ge C\Lambda$.

1. Un digrafo sin lazos sobre $m$ vértices que satisface $R(g,\beta,\tau)$, con grados mínimos de entrada y salida al menos $\gamma m$ y grado máximo de salida a lo sumo $am$, tiene un ciclo hamiltoniano. Para cualesquiera $1\le p\le cg^2m$ pares ordenados $(a_i,b_i)$ con los $2p$ vértices distintos, existen caminos dirigidos de $a_i$ a $b_i$ disjuntos en vértices cuya unión cubre el digrafo. Para una adyacencia simétrica esto da caminos no dirigidos.
2. Sea $G$ bipartito con dos partes de tamaño $m$. Supongamos que su matriz de incidencia satisface $R(g,\beta,\tau)$ y que todos los grados pertenecen a $[\gamma m,am]$. Para $1\le p\le c\min\{g^2,\beta\}m$, cualquier elección de $p$ pares disjuntos con extremos en partes opuestas se puede unir mediante caminos disjuntos en vértices que cubren ambas partes.

*Demostración.* Construimos primero caminos cortos que evitan los vértices ya usados. Esos caminos forman escaleras capaces de absorber los ciclos de un factor. Una vez construido el ciclo hamiltoniano, forzamos los extremos prescritos identificando cada llegada con la siguiente salida.

### 6.1. Caminos cortos que evitan un conjunto prescrito

Sean inyectivas las aplicaciones de filas y columnas desde un nuevo conjunto de orden $m'$ al conjunto original, con $m'\ge(1-g/4)m$. Al omitir la diagonal, la relación resultante satisface $R(g/2,\beta/2,2\tau)$ si $\beta m\ge2$. En efecto, la ventana intermedia nueva está contenida en la anterior, $(1-g/2)m'\ge(1-g)m$, y omitir la diagonal elimina a lo sumo $m'$ entradas de cualquier rectángulo. El grado inferior es al menos $\gamma m-(m-m')-1\ge\gamma m'/2$ y el grado superior de salida a lo sumo $am\le2am'$. Para un subgrafo inducido de un digrafo sin lazos, la diagonal ya estaba vacía.

Para un conjunto de filas $X$, sea $R^+(X)$ el conjunto de vértices que reciben al menos $\beta m/2$ arcos de $X$. Si $\tau m\le|X|\le(1-\tau)m$, entonces
$$
|R^+(X)|>|X|+gm.
$$
En caso contrario, las columnas fuera de $R^+(X)$, junto con $X$, satisfacen la condición de tamaño y reciben menos de $\beta m^2$ arcos. Si $|X|>(1-\tau)m$, cada vértice tiene al menos $(\gamma-\tau)m\ge \beta m/2$ vecinos entrantes en $X$. La transpuesta da las afirmaciones correspondientes para $R^-(X)$.

Quitamos un conjunto prohibido de a lo sumo $gm/8$ vértices, disjunto de los extremos elegidos $u,v$, y aplicamos una vez la estimación de restricción. La primera capa es la vecindad de salida de $u$ que queda. Para un camino dirigido, tomamos sucesivas vecindades robustas de salida. Para uno alternante que empieza por un arco en sentido directo, tomamos sucesivamente vecindades robustas de entrada, salida, entrada, y así sucesivamente. En el grafo restringido, la primera capa supera el extremo inferior de la ventana intermedia. Cada capa intermedia gana al menos $gm'/2$ vértices. Después de una capa que supera la ventana aparecen todos los vértices, y las capas completas siguen siendo completas. Podemos terminar en $v$ tras a lo sumo $12/g$ pasos. Para un camino alternante podemos elegir una longitud de al menos cinco y congruente con $1$ módulo $4$. Reconstruimos el camino hacia atrás, excluyendo $u$ y los vértices ya usados. Cada paso robusto ofrece al menos $\beta m/8>12/g+2$ predecesores cuando $m\ge C_1/(\beta g)$. La primera capa aporta la última adyacencia necesaria con $u$.

### 6.2. Un factor de ciclos sin ciclos cortos

Construimos un factor generador dirigido de ciclos largos. El teorema de Hall da primero un factor sin controlar las longitudes. Para eliminar uno de los ciclos más cortos, lo abrimos en un camino y cambiamos su extremo libre modificando un arco entrante a la vez. La cota del rectángulo da suficientes extremos posibles para cerrar un ciclo más largo sin crear un ciclo tan corto como el que abrimos.

Para el teorema de Hall, las filas son los orígenes de los arcos y las columnas sus destinos. Un conjunto no vacío pequeño de filas tiene suficientes vecinos por el grado mínimo de salida. Para un conjunto intermedio basta la desigualdad de crecimiento. Uno que supera la ventana intermedia alcanza todas las columnas por el grado mínimo de entrada.

El umbral de los ciclos cortos es $k_0=\lfloor \beta m/16\rfloor$. Para $1\le \ell<k_0$, supongamos que existe un factor de longitud mínima de ciclo al menos $\ell$. Entre ellos elegimos uno con la menor cantidad de ciclos de longitud $\ell$. Si esta cantidad es positiva, elegimos $x$ en uno de sus ciclos de longitud $\ell$ y retiramos el arco que entra en $x$. Queda un camino $P_0$ que empieza en $x$, junto con una colección de ciclos. Es un prefactor en la terminología de Lo y Patel [7, §5].

De un prefactor cuyo extremo final es $v$, un arco $vw$, con $w\ne x$, da otro prefactor. Añadimos $vw$, retiramos el arco anterior que entra en $w$ y tomamos como extremo final el predecesor anterior de $w$. En cada extensión prohibimos que el nuevo extremo final esté entre los primeros o los últimos $k_0$ vértices del camino abierto. Sea $S_j$ el conjunto de extremos que se alcanzan en a lo sumo $j$ extensiones y sea $\pi_0$ la permutación sucesora del factor original. Pongamos $Y=(V\setminus\pi_0(S_{j+1}))\setminus\{x\}$. Para $v\in S_j$ fijamos un prefactor que prueba que se puede alcanzar ese vértice. Sea $\pi_F^{-1}(w)$ el predecesor del destino $w\ne x$ en este prefactor. Cada extensión cambia el arco entrante de exactamente uno de esos destinos. Por tanto, a lo sumo $j$ destinos cumplen $\pi_F^{-1}(w)\ne\pi_0^{-1}(w)$. Entre los restantes, a lo sumo $2k_0$ tienen un predecesor prohibido, ya que $\pi_0$ es una permutación y el conjunto prohibido tiene tamaño a lo sumo $2k_0$. Todo arco $vw$ con $w\in Y$ pertenece a una de estas dos clases. Cualquier otra extensión así alcanzaría $\pi_0^{-1}(w)\in S_{j+1}$, lo que contradice $w\in Y$. Por tanto,
$$
e(S_j,Y)\le |S_j|(2k_0+j).
$$
Si $S_j$ está en la ventana intermedia y $|S_{j+1}|\le |S_j|+gm-1$, entonces $|Y|\ge m-|S_{j+1}|-1$ da $|S_j|+|Y|\ge(1-g)m$. La cota del rectángulo da $e(S_j,Y)\ge \beta m^2$ y contradice la cota superior anterior cuando $2k_0+j<\beta m$. Por tanto, $|S_{j+1}|>|S_j|+gm-1$ en toda la ventana intermedia. Al comienzo, el extremo final tiene al menos $\gamma m$ vecinos de salida. Al excluir $x$ y los destinos con predecesor prohibido, quedan al menos $\gamma m-2k_0-1\ge \tau m$ extremos nuevos distintos. Para $m\ge C_1/(\beta g)$ con una constante absoluta $C_1$ suficientemente grande, se cumplen $gm-1\ge gm/2$ y $2k_0+\lceil4/g\rceil+4<\beta m$. El conjunto alcanzable supera entonces $(1-\tau)m$ en ese número de extensiones. Su intersección con $N^-(x)$ contiene más de $(\gamma-\tau)m>\ell$ vértices. Al menos uno está fuera de los $\ell$ vértices originales de $P_0$ y puede cerrar el camino.

El testigo del extremo elegido usa al menos una extensión. En la primera, todos los vértices de $P_0$ están prohibidos como nuevos extremos, de modo que el arco nuevo entra en otro ciclo y lo añade a $P_0$. En adelante, un arco que entra en otro ciclo añade ese ciclo al camino actual. Si el arco entra en el camino actual, cortamos antes de su destino, retiramos un segmento final y lo convertimos en un ciclo. Como el predecesor está fuera de los últimos $k_0$ vértices, el segmento retirado contiene al menos $k_0$ vértices. También está fuera de los primeros $k_0$ vértices, así que el prefijo original $P_0$, de orden $\ell<k_0$, sobrevive entero al corte. Cada extensión permitida conserva entonces $P_0$ y no crea ciclos de longitud menor que $k_0$. El extremo final queda fuera de $P_0$, de modo que al cerrar el camino abierto en $x$ obtenemos un ciclo de orden estrictamente mayor que $\ell$. Todo otro ciclo final de longitud a lo sumo $\ell$ viene del factor inicial y evita $x$. Los conjuntos de vértices de los ciclos finales de longitud $\ell$ forman por tanto un subconjunto propio de la colección original, pues el ciclo abierto contenía $x$. Esto contradice la elección del factor. La inducción en $\ell$ da un factor de longitud mínima de ciclo al menos $k_0$. El argumento subsiste tras las pérdidas constantes de parámetros debidas a una restricción.

### 6.3. Escaleras y absorción

Elegimos los extremos de las escaleras que absorberán ese factor. Sean
$$
\nu=\lceil128a/\beta\rceil,\qquad
P=\left\lceil64\gamma^{-2}\bigl(\nu+3\log(m+1)\bigr)\right\rceil.
$$
Necesitamos $P$ pares ordenados $(u,v)$ con los $2P$ extremos distintos, de modo que para cada $(x,y)$ al menos $\nu$ de ellos tengan los arcos $ux$ y $yv$. Elegimos cada par ordenado uniformemente entre vértices distintos aún sin usar. Si $2P\le\gamma m/4$ y $\gamma m\ge8$, la probabilidad condicional de compatibilidad con un $(x,y)$ fijo supera $\gamma^2/8$. Basta contar los vértices aún sin usar en $N^-(x)$ y $N^+(y)$ y excluir las elecciones iguales. Si $c(x,y)$ es el número de pares compatibles ya elegidos, la esperanza condicional de $2^{-c(x,y)}$ disminuye en cada paso por un factor a lo sumo $1-\gamma^2/16$. Por tanto, la esperanza de la suma de $2^{-c(x,y)}$ sobre las $m^2$ elecciones de $(x,y)$ es menor que $2^{-\nu}$. Alguna elección tiene entonces la propiedad requerida.

Para cada $(u,v)$ elegido, tomamos un camino alternante simple de longitud $4q+1$ de $u$ a $v$, escrito en el orden
$$
x_0,x_1,\ldots,x_{2q},x_{2q}^*,\ldots,x_1^*,x_0^*,
\qquad x_0=u,\quad x_0^*=v.
$$
Para cada $i<2q$ impar elegimos un camino dirigido $Q_i$ de $x_i$ a $x_i^*$. Cada camino evita los demás vértices reservados y todos los ya usados salvo sus extremos. En particular, el interior de $Q_i$ evita todo el camino alternante. Para $0\le i<2q$ par, el peldaño ordinario de $x_i$ a $x_i^*$ recorre $Q_{i+1}$. El último peldaño es el arco $x_{2q}x_{2q}^*$. Los peldaños son disjuntos y particionan los vértices de la escalera.

Ordenamos cíclicamente todos los peldaños de todas las escaleras. Unimos el vértice final de cada peldaño al inicial del siguiente mediante un camino dirigido corto que evita los demás vértices de las escaleras y los interiores de las conexiones anteriores. Obtenemos un ciclo dirigido simple $C_0$. Cada escalera usa $O(1/g)$ caminos cortos de orden $O(1/g)$, incluidas las conexiones. Por tanto la construcción usa a lo sumo $KP/g^2$ vértices, contando los extremos reservados, para una constante absoluta $K$. Elegimos la constante $C$ del lema de modo que $KP/g^2\le gm/8$. En efecto, en $m_0=C\Lambda$ se cumple $\log(m_0+2)=O(\log C+\log(2/(\gamma \beta g)))$, y $(\nu+3\log(m+1))/m$ decrece para $m\ge m_0$. La misma elección asegura $2P\le\gamma m/4$, $\gamma m\ge8$ y $m\ge C_1/(\beta g)$, como se usó antes.

Eliminamos $V(C_0)$. El orden restante $m'$ es al menos $m/2$, y la restricción satisface $R(g/2,\beta/2,2\tau)$. El factor residual construido arriba tiene todos sus ciclos de longitud al menos
$$
k'=\lfloor \beta m'/32\rfloor\ge \beta m/128.
$$
El teorema de Hall permite asignar estos ciclos a escaleras distintas. Una colección de $j$ ciclos aporta al menos $jk'$ arcos de orígenes distintos y destinos distintos. Para cada arco $y\to x$, al menos $\nu$ escaleras tienen sus extremos $(u,v)$ compatibles con $(x,y)$. Una escalera fija tiene a lo sumo $am$ arcos compatibles de la colección. Sus destinos son vecinos de salida distintos de $u$ en el digrafo original, cuyo grado máximo de salida es a lo sumo $am$. Por tanto, la colección tiene al menos $jk'\nu/(am)\ge j$ escaleras vecinas.

De cada ciclo residual retiramos un arco $y\to x$ que demuestra su compatibilidad con la escalera asignada. Así el ciclo se abre en un camino dirigido de $x$ a $y$. En $C_0$ cada peldaño ordinario ocupa un subcamino dirigido contiguo, que llamamos su intervalo. Al recorrer $C_0$, los peldaños de una escalera pueden estar separados por peldaños de otras escaleras.

Aplicamos el intercambio de escalera de Lo y Patel [7, Lema 4.4], cuya versión para una sola escalera fue formalizada anteriormente por el autor [23]. En el primer intervalo de la escalera asignada tomamos el arco $ux$, recorremos el ciclo abierto hasta $y$ y tomamos $yv$. Para cada $i\ge2$ par sustituimos el peldaño ordinario de $x_i$ a $x_i^*$ por el peldaño que pasa por $Q_{i-1}$. Cada intervalo conserva sus dos extremos y cada camino $Q_i$ de índice impar aparece una sola vez entre los nuevos peldaños. Los caminos que conectan intervalos consecutivos en $C_0$ conservan su orden. Las escaleras son disjuntas, el emparejamiento de Hall asigna los ciclos residuales a escaleras distintas y esos ciclos evitan $C_0$. Al hacer todos los intercambios obtenemos un solo ciclo dirigido que visita cada vértice de la construcción y del grafo residual exactamente una vez. En [7, Teorema 6.1] también se usa un factor de ciclos en un argumento de absorción.

La construcción del ciclo hamiltoniano solo requiere $16\tau\le\gamma$ al comienzo. Tanto los caminos cortos que evitan vértices ya usados como el factor de ciclos largos en el complemento de $C_0$ requieren una restricción. Tras cualquiera de ellas, el parámetro de grado es al menos $\gamma/2$ y el de ventana a lo sumo $2\tau$, de modo que el primero es al menos cuatro veces el segundo. Esto basta para crecer desde la primera capa del camino y para los pasos de inicio y cierre del argumento con prefactores.

### 6.4. Recuperación de los pares prescritos

Falta prescribir los pares de extremos. Los denotamos por $(a_1,b_1),\ldots,(a_p,b_p)$ y leemos los índices cíclicamente. Identificamos $b_i$ y $a_{i+1}$ en una marca $z_i$, con $b_i$ como representante de entrada y $a_{i+1}$ como representante de salida. Conservamos los demás vértices y definimos la adyacencia mediante los representantes de salida y de entrada. Las dos aplicaciones de representantes son inyectivas, así que se aplican las estimaciones de restricción. Unimos $z_1,\ldots,z_p$ en orden con caminos dirigidos cortos que evitan las demás marcas y los interiores ya usados. Para $p=1$, el camino consta de la única marca. En total usamos o reservamos $O(p/g)$ vértices, dentro de lo permitido para el conjunto prohibido si $p\le cg^2m$.

Contraemos este camino, usando el primer vértice para los arcos entrantes y el último para los salientes. Encontramos un ciclo hamiltoniano, expandimos el camino y separamos las marcas. El intervalo después de $z_{i-1}$ y hasta $z_i$ se levanta a un camino dirigido de $a_i$ a $b_i$. Si las marcas son consecutivas, el intervalo se levanta a un solo arco. Los caminos obtenidos cubren cada vértice sin marca exactamente una vez. Cada una de las dos identificaciones reduce a lo sumo por un factor dos cada uno de $g,\beta,\gamma$ y multiplica a lo sumo por dos cada uno de $\tau,a$. Cada identificación reduce así la razón $\gamma/\tau$ a lo sumo por cuatro. Incluso después de una tercera pérdida de este tipo, debida a los índices emparejados del caso bipartito, la razón inicial $4096$ deja una razón de al menos $64$, mayor que el $16$ usado para la hamiltonicidad. Disminuir $c$ y aumentar $C$ por factores absolutos da las cotas necesarias para el conjunto prohibido y el orden tras las restricciones.

Para la conclusión bipartita orientamos cada par solicitado desde su extremo en $A$ hacia el extremo en $B$. Para elegir un emparejamiento perfecto retiramos temporalmente las aristas entre dos terminales. Esto reduce cada grado a lo sumo en $p$ y quita a lo sumo $p^2$ aristas de cualquier rectángulo. Para $p\le c\min\{g^2,\beta\}m$, las cotas necesarias de grado y rectángulo se conservan salvo factores constantes, de modo que el argumento de Hall da un emparejamiento perfecto. Denotamos sus aristas por $A_iB_i$. Volvemos al grafo original y damos un arco $i\to j$ a los índices emparejados, para $i\ne j$, siempre que $B_iA_j$ sea una arista. Las dos proyecciones son permutaciones independientes de las filas y las columnas, seguidas de la omisión de la diagonal, así que se aplican las estimaciones locales. El emparejamiento dejó cada terminal en un par distinto. Una sucesión dirigida $i_1,\ldots,i_h$ entre índices prescritos se levanta ahora a
$$
A_{i_1},B_{i_1},A_{i_2},B_{i_2},\ldots,A_{i_h},B_{i_h}.
$$
El enlazamiento dirigido de los índices da los extremos prescritos y cubre todos los vértices de las dos partes. $\square$

Para usarlo más adelante, supongamos que una capa bipartita restante tiene lados $A,B$ de tamaños ligeramente distintos. Denotamos por $p_+,p_-$ las cantidades de pares prescritos con ambos extremos en $A,B$, respectivamente, y por $p$ el número total de pares. Supongamos que se cumple el balance $p_+-p_-=|A|-|B|$. Para cada par $(x,y)$ de un mismo lado elegimos un vecino distinto $w$ de $y$ en el lado opuesto, evitando todos los terminales y las elecciones anteriores. Hay a lo sumo $3p$ vértices prohibidos, dentro del margen de grado disponible. Retiramos temporalmente $y$ y sustituimos $(x,y)$ por $(x,w)$. Tras todos los reemplazos, ambos lados tienen el mismo tamaño y todos los pares tienen extremos en lados opuestos. Cada nuevo $w$ ya estaba en esa capa. Si los extremos retirados estaban prescritos fuera de la muestra, la muestra original se conserva entera. Aplicamos el enlazamiento balanceado después de las pérdidas de grado y de rectángulo debidas a los vértices retirados, y añadimos $wy$ en cada extremo modificado. Esto recupera los caminos solicitados en toda la capa original.

## 7. Conexiones a través de la partición invariante

Fijamos la partición obtenida al proyectar el recubrimiento doble. En un bloque ordinario todas las aristas inducidas son aristas del núcleo. En uno emparejado, las aristas del núcleo unen sus dos celdas finas. Toda otra arista de $G$ es una arista de conexión. En toda la prueba, la misma partición sirve para medir las fallas $F,J$, determinar las aristas de conexión y definir los grafos locales donde se construyen los caminos. En particular, permanece fija al retirar temporalmente las raíces en la demostración del Teorema 2.2.

Llamamos *capa* de la componente solicitada de índice $i$ al conjunto de vértices que se le asigna. Para construir las capas primero elegimos sus aristas de conexión y determinamos cuántos vértices debe tomar cada capa de cada bloque. Después asignamos los vértices y unimos dentro de cada bloque los extremos de las conexiones.

### 7.1. Recuento de conexiones en bloques emparejados

Damos signos $+1,-1$ a las dos celdas finas de cada uno de los $r$ bloques, inicialmente de manera independiente entre bloques. Hay $Q=2r$ celdas finas. Un tipo de conexión es un par no ordenado disponible de celdas finas de bloques distintos, o el tipo de arista interna disponible en una sola celda. Definimos una matriz $A$ con una fila por bloque y una columna por tipo. Cada extremo contribuye el signo de su celda a la fila de su bloque. Así, una arista interna a una celda aporta una sola entrada $+2$ o $-2$. Por transitividad de las celdas, todas tienen el mismo número de celdas finas vecinas distintas en otros bloques y la misma disponibilidad del tipo interno. En cada bloque, los recuentos de sus dos celdas se cancelan al contar dos veces el tipo interno. Por tanto, $A\mathbf{1}=0$.

El grafo soporte sobre los bloques es conexo porque $G$ es conexo. Elegimos un árbol generador de ese soporte y un tipo por arista del árbol. Al intercambiar los dos signos en ciertos bloques obtenemos una matriz diagonal de signos $D$ para la cual cada columna de árbol de $DA$ tiene entradas opuestas en los extremos. Estas columnas generan el retículo entero de suma cero. En efecto, enraizamos el árbol y asignamos a cada arista la suma con signo de las demandas bajo ella, con el signo que corresponde a su orientación. Esta es la única solución sobre el árbol, y cada coeficiente tiene valor absoluto a lo sumo la mitad de la norma $\ell^1$ de la demanda. El árbol de un único bloque da la misma afirmación para el retículo de dimensión cero.

Si todas las columnas de $DA$ tienen suma cero, los signos ajustados dan una 2-coloración propia de todo $G$. Recíprocamente, si $G$ es bipartito, su 2-coloración coincide con la local en cada núcleo cruzado conexo, salvo una inversión por bloque. Exigir signos opuestos a lo largo del árbol determina esas inversiones salvo un signo común, y todas las conexiones quedan con signos opuestos. En el caso no bipartito, alguna columna tiene suma $+2$ o $-2$. Dado un vector de demanda $\mathbf{u}$ en las coordenadas ajustadas cuya suma es par, usamos esa columna para cancelar la suma y resolvemos la demanda restante de suma cero en el árbol. Si $\|\mathbf{u}\|_1\le B_{\rm dem}$, el primer coeficiente tiene magnitud a lo sumo $B_{\rm dem}/2$. La demanda restante tiene norma a lo sumo $2B_{\rm dem}$, luego cada coeficiente del árbol tiene valor absoluto a lo sumo $B_{\rm dem}$. En el caso bipartito, la misma cota vale para cualquier demanda de suma cero. Para $B_{\rm dem}$ entero, añadir $(B_{\rm dem}+1)\mathbf{1}$ preserva la demanda y deja cada coeficiente como entero entre $1$ y $2B_{\rm dem}+1$.

### 7.2. Distribución del desequilibrio de signos entre capas

En el bloque $b$, sea $\delta_b$ el número de vértices positivos restantes menos el de negativos restantes. Para la capa $i$, sea $\xi_i$ el vector obtenido al sumar los signos de los extremos originales del camino en las coordenadas de sus bloques. Ponemos $\xi_i=0$ para un ciclo. Entonces $\|\delta\|_1\le f$ y $\|\xi_i\|_1\le2$. Buscamos un vector entero $h_i$ de desequilibrios locales de los lados y un vector positivo $z_i$ de multiplicidades de conexiones tales que
$$
 \sum_i h_i=\delta,\qquad
 \|h_i\|_1\equiv\ell_i\pmod2,\qquad
 A z_i=2h_i-\xi_i.
$$
El factor dos proviene de los caminos alternantes. Para un camino que alterna entre las dos celdas de un bloque, la suma de los signos de sus extremos es el doble de la diferencia entre los tamaños de sus lados. Aplicaremos esta identidad a los caminos locales de cada bloque emparejado.

Fijamos un bloque raíz $o$ y denotamos por $e_b$ sus vectores coordenados. Supongamos primero que $G$ es bipartito. En las coordenadas ajustadas, iniciamos la capa $i$ en $h'_i=(\mathbf{1}^{\mathsf T}D\xi_i/2)e_o$. El vector es entero. Su norma tiene la paridad exigida para el camino o ciclo. La condición sobre todos los extremos hace que $D\delta-\sum_i h'_i$ tenga suma cero. Distribuimos copias con signo de $e_b-e_o$ para $b\ne o$ que realizan esta diferencia. Bastan a lo sumo $f$ copias, porque las coordenadas fuera de $o$ son las de $D\delta$. Cada adición conserva la suma ajustada de su capa y la paridad de su norma. Volver a las coordenadas originales da el $h_i$ buscado, y $D(2h_i-\xi_i)$ tiene suma cero para cada $i$.

Si $G$ no es bipartito, iniciamos todas las capas pares en cero y las capas impares sucesivas alternadamente en $e_o,-e_o$. Su suma es $\omega e_o$ para $\omega\in\{0,1\}$. El anfitrión tiene orden $n=2rm$, de modo que $\sum_b\delta_b\equiv n-f\equiv \omega\pmod2$. Escribimos $\delta-\omega e_o$ como la suma de $\delta_b$ copias con signo de $e_b-e_o$ para $b\ne o$, seguidas de $(\sum_b\delta_b-\omega)/2$ copias con signo de $2e_o$. Un coeficiente negativo invierte aquí el signo de cada copia. Hay a lo sumo $\sum_{b\ne o}|\delta_b|+\tfrac12|\sum_b\delta_b-\omega|\le f+(f+1)/2\le2f+1$ copias. Cada copia conserva la paridad de la norma. La demanda $D(2h_i-\xi_i)$ tiene suma par porque $\xi_i$ tiene cero o dos contribuciones de extremos.

En cualquiera de los casos, asignamos a lo sumo $\lfloor\eta\ell_i\rfloor$ copias a la capa $i$. Las estimaciones de parámetros que siguen dan $\sum_i\lfloor\eta\ell_i\rfloor\ge2f+1$. Los vectores iniciales tienen norma a lo sumo uno y cada copia tiene norma dos. Por tanto,
$$
 \|h_i\|_1\le1+2\eta\ell_i,\qquad
 \sum_i\|h_i\|_1\le t+4f+2.
$$
Aplicamos la construcción entera anterior con $B_{\rm dem}=2\|h_i\|_1+2$. Cada tipo de la capa $i$ tiene multiplicidad entre $1$ y $4\|h_i\|_1+5$. En cada bloque, la suma con signo de los extremos originales y de los extremos de conexión es $\xi_i+Az_i=2h_i$, coordenada por coordenada. En particular, hay un número par de extremos, porque una suma de signos tiene la misma paridad que el número de sumandos.

### 7.3. Bloques ordinarios y elección de aristas de conexión

Para bloques ordinarios tomamos $Q=r$. En cada capa duplicamos cada arista del soporte sobre los bloques. Para una capa de camino añadimos también el camino del árbol entre los bloques de sus extremos prescritos. Si coinciden ambos bloques, ese camino es vacío. Cada bloque tiene entonces un número par de terminales, incluidos los extremos originales. Para ambos tipos de bloque, si hay uno solo y una capa de ciclo carece de tipos de conexión, elegimos una arista del núcleo que sobreviva como arista de cierre. Ahora todas las capas visitan todos los bloques y tienen un número par y positivo de terminales en cada uno.

Un bloque recibe a lo sumo $C r(1+\|h_i\|_1)$ extremos en la capa $i$ y a lo sumo $C r(t+f+1)$ en total. En efecto, una celda fina tiene a lo sumo $Q$ etiquetas disponibles para el otro extremo, y un tipo interno de celda aporta dos extremos. Estas cotas incluyen los terminales originales y la arista de cierre adicional. En el caso ordinario ponemos $h_i=0$.

Para elegir aristas de los tipos prescritos usamos el siguiente recuento de órbitas. Un tipo ordenado disponible de celdas tiene una arista que evita un conjunto $W$ si $2Q^2|W|<n$. Para verlo, sea $G_{\rm orb}$ la unión de los trasladados del grafo de ese tipo bajo un grupo vértice-transitivo que preserva las celdas salvo permutación. La unión es regular de cierto grado $d_{\rm orb}>0$, y hay a lo sumo $Q^2$ trasladados de la etiqueta ordenada. Si $W$ cubriera todas las aristas del tipo inicial, cada trasladado tendría una cubierta de tamaño $|W|$ y, por tanto, a lo sumo $d_{\rm orb}|W|$ aristas. Sumando sobre los trasladados obtendríamos $nd_{\rm orb}/2=|E(G_{\rm orb})|\le Q^2d_{\rm orb}|W|$. El mismo recuento vale para una arista interna de celda.

Consideremos una conexión cuyos extremos deben quedar en celdas $U,V$, permitiendo $U=V$. Sea $W$ la intersección de $U\cup V$ con la unión de los vértices eliminados, los terminales originales, los extremos de conexiones ya elegidas y ambos extremos de todas las conexiones eliminadas. Una arista del tipo prescrito que evita $W$ sobrevive y tiene dos extremos aún sin usar. En el caso emparejado, cada tipo se usa a lo sumo $K=9t+16f+8$ veces en total, al sumar $4\|h_i\|_1+5$ y usar $\sum_i\|h_i\|_1\le t+4f+2$. Una celda fina tiene a lo sumo $Q-2$ tipos hacia otros bloques y a lo sumo un tipo interno, que aporta dos incidencias. En el caso ordinario cada tipo se usa a lo sumo $3t$ veces, pues una capa usa dos copias de una arista del soporte y a lo sumo otra copia en su camino del árbol. En ambos casos hay a lo sumo $2QK$ extremos ya elegidos en $U\cup V$. Así,
$$
 |W|\le f+2t+2j_q+2QK,\qquad 2Q^2|W|\le72Q^3(t+f+j_q).
$$
Aquí $t\ge1$ y $Q\ge1$. Como $Q\le4/\alpha$, $t\le n/L$ y $f+j_q\le c\alpha^3n$, la última cantidad es a lo sumo $4608(\alpha^3/C+c)n$. Con las elecciones de la sección 8.1 es estrictamente menor que $n$, como requiere el recuento de órbitas.

Cuando hay un solo bloque y no hay tipos de conexión, reservamos una arista del núcleo para cada capa de ciclo. En cada paso los terminales originales y los dos extremos de cada arista de cierre anterior ocupan a lo sumo $2t$ vértices en total. Un vértice fuera de ese conjunto y de $F$ tiene al menos $d_*-j_c-f-2t>0$ vecinos disponibles en el núcleo, donde $d_*\ge\alpha n/2$ es el grado del núcleo. Esto permite elegir consecutivamente las aristas de cierre con extremos disjuntos y ajenos a los terminales originales.

### 7.4. Órdenes locales con sumas de filas y columnas prescritas

En el caso ordinario, distribuimos el total de la fila $\ell_i$ entre las columnas de tamaños $|C_b\setminus F|$, donde $C_b$ es el bloque $b$. Redondeamos la distribución proporcional con error menor que uno, preservando ambos conjuntos de sumas. Para cualquier matriz no negativa con sumas enteras de filas y columnas, tomamos las partes enteras y enviamos los márgenes enteros restantes por una red bipartita. Damos a cada entrada fraccionaria una arista de capacidad uno. Las partes fraccionarias forman un flujo factible. La integralidad del flujo da el redondeo. Cada columna ordinaria tiene tamaño al menos $n/r-f\ge n/(2r)$ bajo las condiciones de la sección 8.1. Su cuota redondeada en la fila $i$ es por tanto al menos $\ell_i/(2r)-1$, antes de quitar sus terminales fijos.

En un bloque emparejado, escribimos $f_{A,b},f_{B,b}$ para las cantidades de vértices eliminados en sus lados positivo y negativo. Para un entero con signo $u$ escribimos $u^+=\max(u,0)$ y $u^-=\max(-u,0)$, y ponemos $H_b^\pm=\sum_i h_{i,b}^\pm$. Como $\sum_i h_{i,b}=\delta_b=f_{B,b}-f_{A,b}$, las dos expresiones que siguen
$$
 c_b=m-f_{A,b}-H_b^+=m-f_{B,b}-H_b^-,
 \qquad a_i=\frac{\ell_i-\|h_i\|_1}{2}
$$
determinan un margen común por columna y un margen entero por fila. Las estimaciones globales dan $c_b\ge m/2$ y las estimaciones por capa dan $a_i\ge\ell_i/4$. Sus totales coinciden porque la suma de los órdenes de las componentes es $n-f$ y el número total de vértices que aportan al desequilibrio con signo es $\sum_i\|h_i\|_1$. Redondeamos la matriz $a_i c_b/\sum_j a_j$ como antes y obtenemos enteros $x_{i,b}$. Dado que $\sum_i a_i\le n/2$ y $m=n/(2r)$,
$$
 x_{i,b}\ge\frac{\ell_i}{8r}-1.
$$
Asignamos $x_{i,b}+h_{i,b}^+$ vértices del lado $A$ y $x_{i,b}+h_{i,b}^-$ del lado $B$ a la capa $i$ en ese bloque. Su diferencia es exactamente el desequilibrio exigido por sus terminales.

### 7.5. Protección de los terminales y distribución de las parejas de los vértices eliminados

Necesitamos un emparejamiento en el núcleo emparejado *completo*, incluidos los vértices eliminados, para identificar las parejas que sobreviven. Sea $S$ el conjunto de vértices eliminados y terminales fijos de ese núcleo. Solo para este emparejamiento, quitamos las aristas eliminadas del núcleo y todas las aristas cuyos dos extremos están en $S$. Esta segunda restricción quita a lo sumo $|S_A||S_B|$ aristas de cualquier rectángulo y cuesta a lo sumo $|S|$ en grado máximo. El grado mínimo que queda es al menos $\gamma m-j_c-|S|$, y cada rectángulo de prueba conserva al menos $\beta m^2-j_cm-|S_A||S_B|$ aristas. Aquí $|S|/m=O(r^2(\varepsilon+1/L+1/n))$ por la sección 7.3. Con el margen de la sección 8.1, el grado mínimo es al menos $\tau m$ en ambos lados y queda alguna arista en cada rectángulo intermedio con suma de tamaños al menos $m$. Esto implica la condición de Hall. Un $X$ no vacío de tamaño menor que $\tau m$ tiene suficientes vecinos por el grado de un solo vértice. Si $|X|>(1-\tau)m$, cada vértice del lado opuesto tiene un vecino en $X$. En el rango intermedio, la desigualdad $|N(X)|<|X|$ produciría el rectángulo vacío $X\times(B\setminus N(X))$. Elegido el emparejamiento, levantamos la prohibición adicional de aristas para construir los caminos locales.

Toda arista emparejada que incide en un terminal tiene su otro extremo fuera de $S$. Ambos vértices sobreviven y se asignan juntos a la única capa de ese terminal. Cada par que contiene un vértice eliminado deja un vértice restante. Omitimos temporalmente el subíndice del bloque y escribimos $u_A=f_B$ y $u_B=f_A$ para las cantidades de esos vértices en los lados respectivos. El número de pares libres adicionales que debemos separar en el bloque $b$ es
$$
 q_b=\max(0,H^+-u_A)=\max(0,H^--u_B).
$$
La igualdad se deduce de $H^+-H^-=u_A-u_B$. Antes de separar estos pares hay al menos $m-f_A-f_B-\sum_iT_{i,b}$ pares libres, donde $T_{i,b}$ cuenta los pares que contienen terminales en la capa $i$. La sección 7.3 acota el término que se resta por $O(r(t+f+1))$, mientras que $q_b\le H^+\le t+4f+2$. Con nuestras constantes, el total resultante dividido por $m=n/(2r)$ es $O(r^2(\varepsilon+1/L+1/n))<1$. Hay por tanto $q_b$ pares libres distintos disponibles para separar. Los dos conjuntos contienen ahora $u_A+q_b$ y $u_B+q_b$ vértices sueltos disponibles. Se pueden distribuir por separado entre las capas según los cupos $h_{i,b}^+$ y $h_{i,b}^-$. En cualquiera de los lados sobran
$$
 R_b=u_A+q_b-H^+=u_B+q_b-H^-\le\min\{f_A,f_B\}.
$$
Si $q_b>0$, ese resto es cero. Si $q_b=0$, tanto $u_A$ como $u_B$ lo acotan. Una biyección entre los vértices sobrantes de lados opuestos da pares balanceados para el recuento, aunque sus dos vértices pueden no ser adyacentes. El redondeo de las cuotas proporcionales da enteros no negativos $R_{i,b}$ de suma $R_b$ y con error estrictamente menor que uno respecto de $R_b\ell_i/(n-f)$. En particular, $R_b=0$ da $R_{i,b}=0$ en cada capa.

El cupo que queda de pares libres intactos del emparejamiento es
$$
 s_{i,b}=x_{i,b}-T_{i,b}-R_{i,b}.
$$
Su suma sobre $i$ es exactamente $m-f_A-f_B-\sum_iT_{i,b}-q_b$, el número de pares libres intactos que quedan en el bloque. En efecto, $T_{i,b}=O(r(1+\eta\ell_i))$ por el recuento de extremos y $R_{i,b}\le f\ell_i/(n-f)+1$ por el redondeo. Dividir su suma por $\ell_i/r$ da $O(r^2(1/L+\eta+\varepsilon))$. Los cupos de vértices sueltos ya se contaron en el margen de fila $a_i$. Por tanto, $s_{i,b}\ge\ell_i/(16r)$ tras reducir los presupuestos y aumentar $L$. En un bloque ordinario restamos sus terminales fijos directamente de las cuotas redondeadas de vértices y obtenemos la misma cota inferior. Aplicamos el muestreo simultáneo a los conjuntos de vértices libres o de pares intactos libres, incluyendo todos los vértices ya asignados en las listas correspondientes de anclas externas. Cada capa obtiene así su cupo exacto y las cotas de rectángulos y grados requeridas, incluidos los grados de sus anclas.

### 7.6. Unión de las piezas en una sola componente

Fijemos una capa. Sus aristas reales seleccionadas emparejan sus propios terminales. Si la capa representa un camino, unimos sus extremos prescritos con una arista virtual. Así obtenemos un emparejamiento perfecto de los terminales de la capa. En cada bloque su número es par, por lo que podemos elegir un segundo emparejamiento perfecto uniendo terminales dentro de un mismo bloque. La unión de los dos emparejamientos consiste en circuitos alternantes. Un par usado en ambos forma un circuito de longitud dos con dos copias del par.

Supongamos que queda más de un circuito. Algún bloque tiene terminales de dos circuitos distintos. En efecto, cada bloque tiene un terminal en la capa (sección 7.3). Si cada uno intersectara solo un circuito, lo etiquetaríamos por ese circuito. Cada arista del soporte entre bloques está representada por una conexión real en esta capa. Para bloques ordinarios, la sección 7.3 duplicó cada arista del soporte. Para bloques emparejados, las secciones 7.1–7.2 dieron multiplicidad positiva a cada tipo disponible. Los bloques en los extremos de una arista del soporte tendrían entonces la misma etiqueta, la del circuito que contiene esa conexión. Como el soporte es conexo, todas las etiquetas coincidirían y quedaría un solo circuito. Lo mismo ocurre si hay un solo bloque, pues allí están todos los terminales.

En un bloque compartido retiramos un par local de cada uno de los dos circuitos que se encuentran allí. Esto abre cada circuito en un camino. Unimos los caminos por ambos extremos mediante dos pares cruzados dentro del bloque. El nuevo circuito contiene exactamente los terminales de los dos anteriores. Cada intercambio reduce en uno el número de circuitos y conserva las aristas reales y la virtual, cuando existe. Al repetirlo queda un solo circuito alternante.

En un bloque ordinario aplicamos el enlazamiento local generador a los pares locales. Para un bloque emparejado, escribimos $p_+,p_-$ para las cantidades de pares $++$ y $--$. La identidad de signos en los extremos da $p_+-p_-=h_{i,b}$, exactamente la diferencia de tamaños de los lados asignados a esta capa. Para cada par $x,y$ del mismo lado elegimos un vecino nuevo $z$ de $y$ en el lado opuesto, evitando todos los terminales fijos y las elecciones anteriores. La cota de grado en cada ancla y la cota local de terminales permiten elegirlos sucesivamente en la muestra buena. Reservamos $yz$, retiramos temporalmente $y$ y usamos $x,z$ como par local. Cada vértice retirado era un ancla fija, así que la muestra buena está intacta. Los dos lados perdieron, respectivamente, $p_+$ y $p_-$ extremos asignados. Como su diferencia original era $p_+-p_-$, ahora tienen el mismo tamaño y todos los pares solicitados unen lados opuestos. Aplicamos la estimación de estabilidad al añadir anclas y el enlazamiento bipartito local. Después recuperamos $y$ añadiendo la arista reservada.

Sustituimos cada par local del circuito por su camino local. Para una capa de camino quitamos la arista virtual, de modo que quedan los dos extremos prescritos. Dentro de cada bloque los caminos locales son disjuntos en vértices y cubren precisamente lo asignado a la capa. Solo usan aristas restantes del núcleo, incluidas las reservadas para extremos de un mismo lado. Toda conexión de un tipo real está fuera del conjunto $E_0$ de aristas del núcleo. Une bloques distintos o queda en una misma celda fina de un bloque emparejado, por lo que no puede aparecer en un camino local.

En la sección 7.3 hay un caso adicional. Una capa de ciclo en un solo bloque sin tipos de conexión usa como arista de cierre una arista auxiliar del *núcleo*. Sus extremos son los únicos terminales de la capa. El camino local entre ellos tiene orden $\ell_i\ge3$, de modo que sus extremos no son consecutivos en el camino y la arista de cierre queda sin usar. En todos los casos, la capa da una sola componente simple de orden $\ell_i$. Las asignaciones a las capas particionan los vértices restantes.

La sección 8 verifica los tamaños de muestra, los recuentos locales de pares y los presupuestos de fallas que requiere esta construcción.

## 8. Cotas en función de la densidad y obstrucción por ciclos impares

### 8.1. Elección de las dos constantes globales

*Demostración del Teorema 2.1.* Las secciones 3 a 7 construyen la partición, los enlazamientos locales y sus uniones. Elegimos $C$ y $c$ en un orden que permita las tres construcciones. En este cálculo $\alpha$ denota la densidad efectiva truncada $\min(d/n,1/2)$. Si la densidad declarada es menor, las hipótesis exigen componentes más largas y permiten menos fallas, de modo que se aplica la misma construcción. Sea $r$ el número de bloques proyectados, con $1\le r\le2/\alpha$. El número acotado de restricciones y de reindexaciones por emparejamientos solo cambia las constantes absolutas de las estimaciones siguientes.

| Cantidad que se debe controlar | Escala suficiente o cota superior |
|---|---|
| Tamaño de un lado para heredar cotas de muestreo y grado | $C_0\alpha^{-4}r^{-5/2}\log(4/\alpha)$ |
| Tamaño de un lado para enlazar los pares prescritos | $C_0\alpha^{-6}r^{-4}$ |
| Pares locales permitidos, como fracción del tamaño final de un lado | $c_0 g^2\asymp\alpha^2 r$ |
| Fracción eliminada de una celda fina | $C_0r^2(\varepsilon+1/L+1/n)$ |
| Vértices asignados, como fracción de una muestra libre | $C_0r^2(\eta+\varepsilon+1/L)$ |
| Fracción de la cota de órbitas utilizada para evitar los vértices ya usados | $C_0r^3(\varepsilon+1/L+1/n)$ |

Las dos primeras filas explican el exponente. Para el muestreo tenemos $\min(g^2,\beta)=g^2$. Para el enlazamiento, la cota local de tamaño es una constante multiplicada por
$$
 \gamma^{-2}g^{-3}
 \left(\frac{a_+}{\beta}+\log\frac{2}{\gamma\beta g}\right).
$$
Aquí $a_+/\beta\asymp\alpha^{-1}r^{-1/2}\ge c_1\alpha^{-1/2}$, de modo que el primer término del paréntesis domina el logaritmo salvo un factor absoluto. Al usar $\gamma\asymp\alpha r$ y $g\asymp\alpha\sqrt r$ obtenemos $\gamma^{-2}g^{-3}(a_+/\beta)\asymp\alpha^{-6}r^{-4}$. En particular, en este argumento la estimación local de enlazamiento ya exige la sexta potencia cuando $r=1$. Su prueba incluye tanto el costo de construir las escaleras como el de absorber después los ciclos residuales. La Proposición 2.3 da una cota necesaria independiente mediante una familia de ejemplos.

La tabla de la sección 4.3 da una elección suficiente explícita, $\tau_0/\gamma_0\le2^{-18}$, para la ventana del núcleo inicial. Queda $4096\tau\le\gamma$ al entrar al Lema 6.1 y hay margen suficiente tras cada restricción posterior. Elegimos $\eta=c_1'\alpha^3$ y $\varepsilon=c_2'\alpha^3$ con $c_1'$ suficientemente pequeño y luego $c_2'$ suficientemente pequeño en relación con $c_1'$. Como
$$
 \frac{r^2\alpha^3}{g^2}=O(\alpha r),\qquad
 \frac{r^2\alpha^3}{\beta}=O(\alpha\sqrt r),\qquad
 r^3\alpha^3=O(1),
$$
y $r\varepsilon=O(c_2'\beta)$, estas elecciones permiten prohibir las aristas adicionales del emparejamiento, retirar los vértices de los conjuntos libres, desplazar terminales y elegir los pares locales. Fijamos, pues, primero la ventana del núcleo, luego $c_1'$ y después $c=c_2'$. Por último aumentamos $C$ hasta que $1/L\le\eta/2$ y la cota $\ell_i/(16r)$ alcance los dos tamaños mínimos de lado de la tabla. Como $n\ge L$, esta elección controla también los términos en $1/n$.

Falta comprobar que caben las asignaciones. Aumentar $C$ en $L=\lceil C\alpha^{-6}\rceil$ hace que $1/L$ y $1/n$ sean suficientemente pequeños en relación con $\alpha^3$. El número de solicitudes satisface $t\le(n-f)/L$, de modo que el número total de cupos disponibles es al menos
$$
 \sum_i\lfloor\eta\ell_i\rfloor
 \ \ge\ \eta(n-f)-t
 \ \ge\ \tfrac12\eta(n-f)
 \ \ge\ 2f+1 .
$$
Cada lado libre contiene al menos $\ell_i/(16r)$ vértices o pares intactos. Esto basta para la cota de enlazamiento porque $r\ge1$, y para la de muestreo porque $\alpha^2\log(4/\alpha)$ está acotado en $(0,1/2]$. Podemos aumentar $C$ una vez más para cubrir el redondeo entero en ambas estimaciones. Los caminos y ciclos construidos en la sección 7 existen así con las constantes uniformes del Teorema 2.1. $\square$

### 8.2. Cota inferior por ciclos impares

*Demostración de la Proposición 2.3.* La Figura 2 muestra el ejemplo de diez vértices. Para la construcción general, sea $q$ el mayor entero impar a lo sumo $2/\alpha$. Entonces $q\ge5$ y $q>2/\alpha-2$. Reemplazamos cada vértice de $C_q$ por un conjunto independiente de $s\ge2$ vértices y unimos conjuntos consecutivos con todas las $s^2$ aristas posibles. El grafo resultante es conexo, no bipartito y vértice-transitivo. Su orden es $qs$ y su grado $2s$, así que $d/n=2/q\ge\alpha$ por grande que tomemos $s$.

Elegimos extremos distintos $x,y$ en la misma fibra. Solicitamos un camino de orden $q-1$ de $x$ a $y$ y un ciclo sobre los vértices restantes. La proyección a $C_q$ enviaría el camino a un paseo cerrado de longitud impar $q-2$. Damos a cada paso del paseo signo $+1$ o $-1$ según su sentido en el ciclo. Al ser cerrado, la suma es divisible por $q$, pero es impar y su valor absoluto es a lo sumo $q-2$. Esto es imposible. Tomar $s$ arbitrariamente grande descarta todo umbral entero universal $L\le q-1$. Por tanto, $L\ge q>2/\alpha-2$. $\square$

![Obstrucción para $q=5$ y $s=2$. La proyección envía los extremos prescritos distintos $x$ y $y$ al vértice $0$. Un camino de orden cuatro entre ellos se proyectaría a un paseo cerrado de longitud tres en el pentágono.](figures/fig-odd-cycle-es.png)

**Observación 8.1 (aislamiento de un vértice).** En cualquier grafo finito simple, un vértice $x$ de grado $d_x$ queda aislado si se eliminan sus $d_x$ vecinos. También queda aislado si conservamos todos los vértices y eliminamos sus $d_x$ aristas incidentes. Para la segunda construcción, consideremos cualquier partición de las aristas en aristas del núcleo y conexiones. Si $k$ aristas de la estrella eliminada están en el núcleo, su grado máximo es exactamente $k$, incluso cuando $k=0$. Las otras $d_x-k$ aristas son conexiones eliminadas. Por tanto, $j_c+j_q=d_x$ para cualquier partición de este tipo.

Para ver la consecuencia en función de la densidad, fijemos $0<\alpha\le2/5$ y tomemos la expansión de un ciclo impar de la Proposición 2.3. Cada vértice tiene $d=2s$ vecinos en un grafo de $n=qs$ vértices. En ambas construcciones el vértice aislado impide un ciclo que pase por todos los que quedan. El anfitrión no es bipartito, y tomar $s$ grande hace que la solicitud de un solo ciclo sea compatible con cualquier orden mínimo prescrito, aun después de eliminar los vecinos. Para cualquiera de las dos elecciones, el costo normalizado es
$$
 \frac{d}{n}=\frac{2}{q},\qquad \alpha\le\frac{2}{q}<\frac{\alpha}{1-\alpha},
$$
pues $2/\alpha-2<q\le2/\alpha$. Esta familia da una cota superior de orden $\alpha$ para un presupuesto universal. El Teorema 2.1 garantiza $c\alpha^3$. Sigue abierto el orden óptimo entre ambos.


## 9. Subdivisiones, ciclos marcados y hamiltonicidad

### 9.1. Subdivisiones con raíces y longitudes prescritas

*Demostración del Teorema 2.2.* Elegimos desde el principio las constantes absolutas del Teorema 2.1 de modo que $\varepsilon\le\alpha/8$ y $L\ge\max(3,\lceil16/\alpha\rceil)$ para todo $0<\alpha\le1/2$. Estas desigualdades se obtienen al acotar $c$ por arriba y $C$ por abajo mediante constantes absolutas en sus definiciones. Sean $\varphi$ y las longitudes $\lambda_e\ge L+1$ las del enunciado. Al sumar $\lambda_e-1$ obtenemos $n-f-|V(H)|$, de modo que $|E(H)|\le n/L$.

Reservamos un vecino distinto $x_{v,e}$ que sobreviva de $\varphi(v)$ para cada incidencia $v\in e$, junto con la arista restante correspondiente. Excluimos los vértices eliminados, todas las raíces y todos los vecinos reservados antes. En cada elección hay al menos
$$
 \alpha n-f-|V(H)|-j_c-j_q-2|E(H)|>0
$$
vecinos elegibles, por la cota de fallas y $L\ge8/\alpha$. Aplicamos el Teorema 2.1 con $F'=F\cup\varphi(V(H))$ y el mismo conjunto $J$ de aristas eliminadas. Para cada $e=uv$ solicitamos un camino de orden $\lambda_e-1$ de $x_{u,e}$ a $x_{v,e}$. Estos extremos son distintos, los órdenes son al menos $L$ y su suma es $n-|F'|$.

En un anfitrión bipartito escribimos $\sigma_v=\sigma(\varphi(v))$. El signo de $x_{v,e}$ es $-\sigma_v$, de modo que la condición de orden del camino para $e=uv$ es precisamente que $\lambda_e$ sea par si y solo si $\sigma_u=\sigma_v$. La condición sobre la suma de signos de los extremos de todas las aristas se convierte en
$$
 -\sum_{v\in V(H)}\deg_H(v)\sigma_v
   =2\left(\Delta_F-\sum_{v\in V(H)}\sigma_v\right).
$$
Esta es la identidad de grados con signo supuesta. Ambas condiciones son necesarias por alternancia y por la suma de los grados con signo en una subdivisión.

Reincorporamos las dos aristas de incidencia reservadas para cada camino. El reemplazo de $e$ tiene ahora $(\lambda_e-2)+2=\lambda_e$ aristas. Los interiores evitan todas las raíces, son disjuntos y juntos cubren todos los vértices restantes que no son raíces. Las raíces aisladas vuelven como vértices aislados del subgrafo generador. Esto demuestra la afirmación. $\square$

Si $H$ no tiene vértices aislados, en cambio podemos cargar sus raíces a la mitad del presupuesto. Elegimos las mismas constantes para que $L\ge4/\varepsilon$. Esto se cumple uniformemente al aumentar $C$ después de fijar $c$. Entonces $|V(H)|\le2|E(H)|\le2n/L\le\varepsilon n/2$ y basta $f+j_c+j_q\le\varepsilon n/2$.

### 9.2. Ciclos marcados

*Demostración del Corolario 2.4.* Sea $p$ el número de caminos solicitados y sea $k_{\mathrm{tot}}=\sum_i k_i$ el número total de marcas de los ciclos marcados. Cada camino y cada distancia marcada usa al menos $L$ unidades del presupuesto de órdenes, de modo que $(p+k_{\mathrm{tot}})L\le n-f$. Reservamos la primera arista de cada tramo marcado para convertir el resto en una solicitud ordinaria de camino.

La partición elegida tiene grado del núcleo al menos $\alpha n/2$. Las constantes comunes dan $L\ge\lceil16/\alpha\rceil$ y $f+j_c\le\varepsilon n\le\alpha n/8$. Para cada marca $w_j$ elegimos un vecino $b_j$ unido a ella por una arista del núcleo que sobrevive. Excluimos todas las marcas, los extremos de los caminos originales y los vecinos elegidos antes. En cada paso se excluyen a lo sumo $f+j_c+2p+2k_{\mathrm{tot}}\le\alpha n/4$ vecinos, por lo que las elecciones pueden hacerse distintas.

Sustituimos el tramo de $w_j$ a $w_{j+1}$ por un camino de orden $g_j$ de $b_j$ a $w_{j+1}$. Los órdenes nuevos junto con los de las componentes intactas siguen sumando $n-f$, y los nuevos extremos son distintos. En un anfitrión bipartito, $b_j$ tiene signo $-\sigma(w_j)$, lo que da la paridad requerida del nuevo camino. El cambio en la suma de signos de los extremos del ciclo marcado $i$ es
$$
 \sum_{j=1}^{k_i}\bigl[-\sigma(w_j)+\sigma(w_{j+1})\bigr]=0 .
$$
Por tanto, la solicitud refinada satisface las condiciones del Teorema 2.1.

Reincorporamos cada arista reservada $w_jb_j$ y recorremos los caminos en el orden prescrito. De $w_j$ a $w_{j+1}$ usamos exactamente $1+(g_j-1)=g_j$ aristas. Los caminos eran disjuntos, así que esta operación da ciclos simples disjuntos que cubren los mismos vértices. Para una sola marca, la arista reservada une los extremos de un camino de orden al menos tres y es distinta de sus aristas. $\square$

La proyección de la Proposición 2.3 da también una obstrucción para las marcas. Dos marcas distintas de la misma fibra en la expansión de un ciclo impar no se pueden unir por un paseo impar más corto que el ciclo de base, pues se proyectaría a un paseo cerrado impar de la misma longitud.

### 9.3. Un solo ciclo generador

*Demostración del Corolario 2.5.* Aumentamos $A$ para que $A^6\ge64C$ y ponemos $\alpha=\min(d/n,1/2)$. Las hipótesis implican $n\ge d\ge A n^{5/6}$, por lo que $n\ge A^6$. Si $\alpha=1/2$, esto da $n\ge64C$. Si $\alpha=d/n$, la cota de grado da $d^6\ge C n^5$ o, equivalentemente, $n\ge C\alpha^{-6}$. Como $n$ es entero, en ambos casos se obtiene $n\ge L$.

Tomamos $F=J=\varnothing$ y solicitamos un solo ciclo de orden $n$. Si el anfitrión es bipartito con partes $U,V$, la regularidad da $d|U|=d|V|$, luego su orden es par y el desequilibrio es cero. La solicitud satisface las condiciones del Teorema 2.1 en ambos casos. $\square$

El exponente $5/6$ expresa cómo varía con la densidad el orden mínimo de las componentes del Teorema 2.1. Para la existencia de un único ciclo hamiltoniano en un grafo de Cayley, [27] da una condición de grado más débil. La extensión a los grafos vértice-transitivos en general se anuncia en [1].

## 10. Verificación formal

Lean representa cada componente mediante una sucesión de vértices. Comprueba que las aristas consecutivas existen, que los ciclos cierran, que las componentes son disjuntas y que cubren todos los vértices restantes. La partición se elige antes que las fallas, las longitudes, los extremos y las raíces. En los ciclos marcados, la permutación sucesora registra el orden cíclico, también si hay una sola marca.

El Apéndice C acota $L\alpha^6$ y $N\alpha^6$ por una misma constante absoluta, de donde sale el umbral redondeado del Teorema 2.1. Lean 4.35.0 comprobó las declaraciones de la tabla en el espacio de nombres `DenseVTSpanning`. Comparator comprobó que los enunciados coinciden con los fijados y Nanoda verificó las demostraciones exportadas.

| Declaración de Lean | Resultado comprobado |
|---|---|
| `e12d_proof` | Teorema 2.1. Órdenes de las componentes y extremos prescritos. |
| `e17_proof` | Teorema 2.2. Subdivisiones generadoras con raíces y longitudes prescritas. |
| `e18Upper_proof` | Teoremas 2.1 y 2.2. Umbrales uniformes y una sola partición en bloques. |
| `e18Lower_proof` | Proposición 2.3. Obstrucción para órdenes pequeños. |
| `x06_anchored` | Corolario 2.4. Coexistencia de componentes marcadas y ordinarias. |
| `anchorPhysical_exact_gaps` | Corolario 2.4. Número de aristas entre marcas sucesivas. |
| `x06_short_odd_gaps_impossible` | Sección 9.2. Imposibilidad de distancias impares cortas en una misma fibra. |
| `one_spanning_cycle_of_routes` | Corolario 2.5. De una solicitud de ciclo a la hamiltonicidad. |
| `slA13_hamiltonian_five_sixths` | Corolario 2.5. La condición de grado da hamiltonicidad a partir de un orden absoluto. |
| `review_hamiltonian_all_orders` | Corolario 2.5. Un coeficiente absoluto funciona en todo orden positivo. |
| `review_global_fault_budget` | Corolario 2.6. Basta contar una vez cada arista eliminada. |
| `review_uniform` | Corolarios 2.7 y 2.8. Partición y constantes comunes para todas las solicitudes. |
| `review_isolated_survivor_obstruction` | Observación 8.1. Un vértice restante aislado impide un ciclo generador. |
| `review_neighborhood_cycle_obstruction` | Observación 8.1. Eliminación de una vecindad completa. |
| `review_linear_fault_obstruction` | Observación 8.1. Fracción de vértices eliminados en expansiones arbitrariamente grandes. |

El suplemento formal [26] contiene las fuentes y los pasos para reproducir las verificaciones. Incluye pruebas independientes en Lean para el corte por emparejamiento después del Corolario 2.6 y para el ejemplo de eliminación de aristas de la Observación 8.1. El intercambio en una escalera de la sección 6.3 procede de una colección anterior del autor [23]. El autor también formalizó la parte de existencia de un ciclo hamiltoniano del teorema a densidad fija de Christofides, Hladký y Máthé [24]. El desarrollo actual demuestra las estimaciones cuantitativas y su ensamblaje en particiones generadoras exactas.

## 11. Problemas abiertos

Aun sin vértices marcados, quedan dos preguntas cuantitativas sobre el teorema de partición. La primera concierne al orden mínimo de las componentes. Sin fallas, la Proposición 2.3 exige un umbral universal de orden mayor que $2/\alpha-2$, mientras que el Teorema 2.1 permite $L=\lceil C\alpha^{-6}\rceil$. ¿Se puede fortalecer la cota de enlazamiento para reducir el exponente superior? En el caso de un solo bloque, el muestreo ya funciona con orden $O(\alpha^{-4}\log(4/\alpha))$.

La segunda pregunta concierne a las fallas cuando el orden mínimo de las componentes puede depender de $\alpha$. ¿Cuál es el mayor presupuesto normalizado para el que toda solicitud compatible aún admite una realización generadora? El presupuesto cúbico suficiente y la obstrucción lineal de la Observación 8.1 dejan un intervalo por determinar. Resolverlo aunque todas las fallas sean de vértices, o todas de aristas, reduciría ese intervalo.

Cuando las aristas eliminadas se cuentan individualmente, hay una restricción sobre los posibles ejemplos. Mader demostró que la conectividad por aristas de un grafo conexo vértice-transitivo de grado positivo $d$ es $d$ [25, Teorema 6, p. 28]. Por tanto, si conservamos todos los vértices, para desconectar el anfitrión hay que eliminar al menos $d\ge\alpha n$ aristas. Un contraejemplo con menos de $d$ aristas eliminadas tendría que impedir la partición generadora prescrita en un grafo restante conexo. En el presupuesto del Teorema 2.1, las aristas del núcleo en $J$ aportan solo su grado máximo. Como $j_c+j_q$ puede ser menor que $|J|$, el teorema de Mader por sí solo no da una cota inferior correspondiente para ese costo.

## Apéndice A. Una estimación directa de cortes invariantes

Para un grafo vértice-transitivo de $M$ vértices y grado al menos $a_0M$, la siguiente construcción da $R$ bloques invariantes de grado interno común $d_R$. Conservan todo el grado original salvo $a_0M/8$, y su coeficiente de corte es al menos $a_0M/(4096\sqrt R)$. En la sección 3 aplicamos la afirmación al recubrimiento doble.

*Demostración.* Sea $\Gamma$ un grupo que actúa transitivamente sobre un grafo regular de grado $d$ y orden $M$, y supongamos que $S$ tiene densidad $\rho=|S|/M\in(0,1/2]$. Para $g\in\Gamma$ uniforme, definimos
$$
 p(x,y)=\Pr\!\left[\mathbf{1}_S(gx)\ne\mathbf{1}_S(gy)\right].
$$
Esta es una pseudométrica invariante. La transitividad y un doble recuento dan, para todo $x$,
$$
 \sum_{y\sim x}p(x,y)=\frac{2e(S,S^{\mathrm c})}{M},
 \qquad
 \Pr[gx,gy\in S]=\rho-\frac12p(x,y).
$$
La suma de estas últimas probabilidades sobre todos los $y$ es $\rho|S|$. En $B_x=\{y:p(x,y)\le \rho/2\}$ cada probabilidad es al menos $3\rho/4$, de modo que $|B_x|\le4|S|/3\le2M/3$.

Pongamos $a=d/M$. Conservamos las aristas $xy$ con $p(x,y)<\min\{a,\rho\}/64$. El grado perdido en cada vértice es a lo sumo
$$
 \frac{128\,e(S,S^{\mathrm c})}{\min\{d,|S|\}}.
$$
Supongamos que esta cantidad es a lo sumo $d/2$. Si el grafo conservado fuera conexo, contendría una geodésica de $x$ a un vértice fuera de $B_x$. Pongamos $K=\lceil12\rho/a\rceil$. Cada vértice a distancia a lo sumo $K+1$ de $x$ en el grafo conservado pertenece a $B_x$, por la desigualdad triangular y $(K+1)\min\{a,\rho\}/64\le14\rho/64$. La geodésica sobrepasa por tanto la distancia $K+1$. Sus vecindades cerradas en las posiciones $0,3,\ldots,3\lfloor K/3\rfloor$ son disjuntas, están contenidas en $B_x$ y juntas contienen al menos $(K/3)(d/2)\ge2\rho M$ vértices. Esto contradice $|B_x|\le4\rho M/3$. Así, las componentes del grafo conservado dan una partición propia invariante. Los grafos inducidos en estas componentes son isomorfos y vértice-transitivos, y cada uno conserva al menos el grado estimado.

Iteramos esta construcción desde un grafo de grado al menos $a_0M$. En una etapa con $R$ bloques iguales de grado interno común $d_R$, ponemos $h_R=a_0M/(4096\sqrt R)$. Si un bloque tiene un corte cuyo lado menor es $S$ y cuya frontera es menor que $h_R\min\{d_R,|S|\}$, refinamos ese bloque mediante la construcción anterior y su grupo completo de automorfismos. Transportamos el refinamiento a los demás bloques. Cada refinamiento al menos duplica $R$, y su pérdida de grado es a lo sumo $128h_R$. La pérdida total es menor que
$$
 \frac{a_0M}{32}\sum_{j\ge0}2^{-j/2}<\frac{a_0M}{8}.
$$
En particular, la pérdida en cada etapa satisface la hipótesis de la mitad del grado que usamos antes. El procedimiento termina, pues aumenta el número de bloques y cada uno contiene al menos $d_R+1$ vértices. Los bloques finales son conexos, y todo corte interno satisface
$$
 e_B(S,B\setminus S)\ge h_R\min\{d_R,|S|,|B\setminus S|\}.
\qquad\square
$$

## Apéndice B. Concentración para los testigos de rectángulos

Fijamos una tupla y las dos posiciones de frontera de la sección 5.1. Sus cuatro comparaciones simultáneas tratan los tamaños de los segmentos iniciales $A,B$, la masa de cada fila muestreada hacia $B$ y la masa total en $A\times B$. Demostramos las estimaciones para la muestra uniforme y para una muestra que contiene un elemento prescrito. En todo el apéndice, $k_{\mathrm{w}}=\lceil256/\beta\rceil$ y $h=\min(g^2,\beta)$.

*Demostración.* Representamos $W$ mediante una muestra ordenada sin reemplazo. Al condicionar a la inclusión de un elemento dado, lo ponemos en la primera posición. Fijamos las posiciones de la tupla, con repeticiones permitidas, y las de los dos elementos de frontera. Para una prueba que usa una fila muestreada concreta, también fijamos su posición. Condicionamos por los valores de esas posiciones y por el primer valor forzado, si lo hay. Hay a lo sumo $j\le k_{\mathrm{w}}+4$ posiciones fijas distintas. Para una función $Z\colon V\to[0,1]$ fijada por este condicionamiento, escribimos $p$ para su media en la población, $\mu$ para su media en la población restante y $b_0$ para su media en los valores fijados. Entonces
$$
\mathbb E[\operatorname{mean}_W Z\mid\text{fixed values}]-p
=\left(\frac js-\frac jm\right)(b_0-\mu).
$$
Para $j=0$ la media condicional es $p$. Las $k=s-j$ posiciones restantes son una muestra uniforme sin reemplazo. La comparación convexa de Hoeffding y su desigualdad para variables acotadas [6, Teorema 4, (6.2) y (2.3)] implican
$$
\Pr\!\left(\left|\operatorname{mean}_W Z-p\right|>g/8
       \,\middle|\,\text{fixed values}\right)
\le 2\exp(-c_1g^2s)
$$
cuando $j/s\le g/16$ y $k\ge s/2$. Aplicamos la estimación a los indicadores de $A$ y $B$.

Para las estimaciones de masa, ponemos $\delta=\beta/64$ y $t=\log 2$. Si $T$ es la suma de $Z$ sobre las $k$ posiciones restantes, la misma comparación convexa, seguida de la cota por la cuerda de $\exp(-tx)$ en $[0,1]$, da
$$
\mathbb E[\exp(-tT)\mid\text{fixed values}]
\le \bigl(1-(1-\exp(-t))\mu\bigr)^k\le\exp(-k\mu/2).
$$
Por la desigualdad de Markov, $T/k\ge\mu/2-\delta/8$ salvo con probabilidad a lo sumo $\exp(-tk\delta/8)$. En este evento,
$$
p-2\operatorname{mean}_W Z\le j/m+j/s+\delta/4\le\delta
$$
cuando $j/s\le\delta/8$. Aplicamos la estimación primero a $Z(y)=D(x,y)\mathbf{1}_B(y)$ para cada $x$ muestreado, y luego a $Z(x)=\mathbf{1}_A(x)w_B(x)$. Obtenemos
$$
w_B(x)\le 2D(\{x\},B\cap W)/s+\delta,\qquad
D(A,B)/m^2\le \frac2s\sum_{x\in A\cap W}w_B(x)+\delta.
$$

Hay a lo sumo $4s^{k_{\mathrm{w}}+3}$ elecciones de posiciones y pruebas. Las estimaciones condicionales son uniformes en los valores fijados, así que una cota de unión da las cuatro comparaciones simultáneamente con probabilidad de falla a lo sumo $\exp(-chs)$. En efecto, la cota inferior para el tamaño de muestra del Lema 5.1, que aquí denotamos por $s_0$, hace que $j/s$ sea suficientemente pequeño para ambas estimaciones de sesgo. Para $C$ suficientemente grande, da además $(k_{\mathrm{w}}+3)\log s\le c_2hs$ para cualquier constante absoluta pequeña $c_2>0$ prefijada. Para comprobarlo, usamos $k_{\mathrm{w}}=O(1/\beta)$ y $\log s_0=O(\log C+\log(2/(\beta g)))$, y luego que $(\log s)/s$ decrece. Estas cotas valen también cuando $s=m$. $\square$

## Apéndice C. El enunciado cuantitativo fijado

Reproducimos la declaración de `SL_Challenge.lean`. Las dos cotas sobre los umbrales enteros implican el umbral redondeado común de la sección 2. El cuantificador existencial de la partición precede a los cuantificadores de fallas y solicitudes dentro de los dos últimos predicados.

```lean
def E18Upper : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ) * α ^ 6 ≤ C ∧ (N : ℝ) * α ^ 6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
        ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
          RoutesAt (c * α ^ 3) L G P ∧ SubdivisionsAt (c * α ^ 3) L G P
```

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

Se utilizaron Claude, de Anthropic, y ChatGPT/Codex, de OpenAI, para explorar y comprobar argumentos y preparar el manuscrito.

El autor es responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

[1] D. Bradač, M. Bucić, M. Christoph, Z. Hunter, O. Janzer, A. Müyesser y B. Sudakov. *Hamilton cycles in vertex transitive graphs of polylogarithmic degree*. Trabajo en preparación. Figura entre los borradores de trabajo de la [página de investigación de M. Bucić](https://sites.google.com/view/matija-bucic/research), consultada el 3 de diciembre de 2026.

[2] D. Christofides, J. Hladký y A. Máthé. *Hamilton cycles in dense vertex-transitive graphs*. Journal of Combinatorial Theory, Series B 109 (2014), 34–72. <https://doi.org/10.1016/j.jctb.2014.05.001>.

[3] M. Christoph, Z. Hunter y B. Sudakov. *Thinning and sprinkling: from robust sampling to almost Hamiltonicity*. 2026. [arXiv:2609.30165](https://arxiv.org/abs/2609.30165).

[4] L. DeBiasio. *Inheritance of expansion and oriented Hamilton cycles in robust expanders: a regularity-free proof*. 2026. [arXiv:2610.09072](https://arxiv.org/abs/2610.09072).

[5] R. J. Faudree y R. J. Gould. *Precise location of vertices on Hamiltonian cycles*. Discrete Mathematics 313 (2013), 2772–2777. <https://doi.org/10.1016/j.disc.2013.08.012>.

[6] W. Hoeffding. *Probability inequalities for sums of bounded random variables*. Journal of the American Statistical Association 58 (1963), 13–30. <https://doi.org/10.1080/01621459.1963.10500830>.

[7] A. Lo y V. Patel. *Hamilton cycles in sparse robustly expanding digraphs*. Electronic Journal of Combinatorics 25 (2018), P3.44. <https://doi.org/10.37236/7418>.

[8] L. Lu y L. A. Székely. *Using Lovász local lemma in the space of random injections*. Electronic Journal of Combinatorics 14 (2007), R63. <https://doi.org/10.37236/981>.

[9] Z. Wang, S. Wei y J. Yan. *Spanning subdivisions in robustly expanding digraphs*. 2026. [arXiv:2604.27452v2](https://arxiv.org/abs/2604.27452v2).

[10] B. Bedert, N. Draganić, A. Müyesser y M. Pavez-Signé. *The Lovász conjecture holds for moderately dense Cayley graphs*. 2026. [arXiv:2603.08675v2](https://arxiv.org/abs/2603.08675v2).

[11] C. Groenland, S. Longbrake, R. Steiner, J. Turcotte y L. Yepremyan. *Longest cycles in vertex-transitive and highly connected graphs*. Bulletin of the London Mathematical Society 57 (2025), 2975–2990. <https://doi.org/10.1112/blms.70134>.

[12] M. Bucić, M. Christoph, A. Pokrovskiy y R. Steiner. *Towards the Lovász conjecture via sublinear expanders*. 2026. [arXiv:2606.09742v2](https://arxiv.org/abs/2606.09742v2).

[13] B. Li y A. Methuku. *A nearly linear bound for the Lovász conjecture*. 2026. [arXiv:2609.38135v2](https://arxiv.org/abs/2609.38135v2).

[14] J. Ma y Z. Zhao. *Linear circumference in vertex-transitive graphs*. 2026. [arXiv:2610.02053](https://arxiv.org/abs/2610.02053).

[15] N. Draganić, R. Montgomery, D. Munhá Correia, A. Pokrovskiy y B. Sudakov. *Hamiltonicity of expanders: optimal bounds and applications*. Forum of Mathematics, Pi 14 (2026), e23. <https://doi.org/10.1017/fmp.2026.10039>.

[16] A. Müyesser. *Hamiltonicity of mildly pseudorandom regular graphs*. 2026. [arXiv:2609.35766](https://arxiv.org/abs/2609.35766).

[17] D. Kühn, D. Osthus y A. Treglown. *Hamiltonian degree sequences in digraphs*. Journal of Combinatorial Theory, Series B 100 (2010), 367–380. <https://doi.org/10.1016/j.jctb.2009.11.004>.

[18] D. Kühn, A. Lo, D. Osthus y K. Staden. *The robust component structure of dense regular graphs and applications*. Proceedings of the London Mathematical Society 110 (2020), 19–56. <https://doi.org/10.1112/plms/pdu039>.

[19] V. Gruslys y S. Letzter. *Cycle partitions of regular graphs*. Combinatorics, Probability and Computing 30 (2021), 526–549. <https://doi.org/10.1017/S0963548320000553>.

[20] M. Pavez-Signé. *Spanning subdivisions in Dirac graphs*. Combinatorics, Probability and Computing 33 (2024), 121–128. [arXiv:2306.03994](https://arxiv.org/abs/2306.03994).

[21] G. N. Sárközy y S. Selkow. *Distributing vertices along a Hamiltonian cycle in Dirac graphs*. Discrete Mathematics 308 (2008), 5757–5770. [Artículo](https://www.sciencedirect.com/science/article/pii/S0012365X07008631).

[22] V. Coll, C. Magnant y P. Salehi Nowbandegani. *Degree sum and graph linkage with prescribed path lengths*. Discrete Applied Mathematics 257 (2019), 85–94. <https://doi.org/10.1016/j.dam.2018.09.008>.

[23] J. P. Traverso Gianini. *Robust expanders: spanning structures and Hamilton decompositions*. Colección de formalizaciones, 2026. [Registro en Palomar, versión 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000032&version=1). [Código fuente en ce7f10c](https://github.com/jtraverso/overfull-criteria/tree/ce7f10c99acd753956f214fa93f1b9f48ecba654).

[24] J. P. Traverso Gianini. *Hamilton cycles in dense vertex-transitive graphs*. Demostración formal en Lean de la existencia de un ciclo hamiltoniano en [2, Teorema 2], 2026. [Código fuente en ec4ba5d](https://github.com/jtraverso/dense-vertex-transitive-hamiltonicity/tree/ec4ba5d3c380d73889c17dfc35a397427718756b). [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000045&version=1).

[25] W. Mader. *Minimale $n$-fach kantenzusammenhängende Graphen*. Mathematische Annalen 191 (1971), 21–28. <https://doi.org/10.1007/BF01433466>.

[26] J. P. Traverso Gianini. *Suplemento formal de Particiones de grafos vértice-transitivos densos en caminos y ciclos de órdenes prescritos*. Preprint 1.0 (2026). <https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/05_formalization/companion-es.pdf>.

[27] D. Bradač, M. Bucić, M. Christoph, Z. Hunter, O. Janzer y A. Müyesser. *Hamilton cycles in Cayley graphs of polylogarithmic degree*. Formalización en Lean de S. Zhang (2026). <https://github.com/shengtongz/lovasz-opus>. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-26-000003&version=1).

[28] Y. Cheng, Z. Wang y J. Yan. *A Dirac-type theorem for arbitrary Hamiltonian $H$-linked digraphs*. 2024, v3 (2025). <https://arxiv.org/abs/2401.17475v3>.

[29] R. J. Gould, C. Magnant y P. Salehi Nowbandegani. *Placing specified vertices at precise locations on a Hamiltonian cycle*. Graphs and Combinatorics 33 (2017), 369–385. <https://doi.org/10.1007/s00373-017-1762-y>.

[30] Y. Cheng, Z. Wang y J. Yan. *Spanning $H$-subdivisions and perfect $H$-subdivision tilings in dense digraphs*. 2024, v3 (2026). <https://arxiv.org/abs/2411.07786v3>.

[31] Z. Wang y S. Wei. *Spanning $H$-subdivisions with prescribed path lengths*. 2026. <https://arxiv.org/abs/2608.15786v2>.

[32] M. Bucić, M. Christoph, A. Pokrovskiy y R. Steiner. *Lovász conjecture holds asymptotically*. 2026. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000015&version=1).
