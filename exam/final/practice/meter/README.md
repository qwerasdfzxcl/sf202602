# 누적 계량기

계량기의 초기값은 `0`이다. `add delta`는 모듈 로컬 상태에 자연수 `delta`를 더하고, `read`는 현재값을 반환한다. 클라이언트는 `read(); add(delta); read()`를 수행하고 `old + delta <= new`를 검사한다. `delta = 0`인 경우도 포함한다.

| 연산 | `Assume`에 전달할 리소스 | `Guarantee`로 돌려줄 리소스 | 반환값 |
| --- | --- | --- | --- |
| `add delta` | `Reading R old` | `Reading R mid ∗ ⌜old + delta <= mid⌝` | `tt` |
| `read` | `Reading R old` | `Reading R cur ∗ ⌜old <= cur⌝` | `cur` |

1. `MeterRes.v`에서 `Reading`, `MeterAuth`의 구현을 채운다. `Reading`은 persistent 스냅샷이다. `mono_list`에 각 증가량을 저장하고 그 합을 계량기 값으로 사용할 수 있다. 리소스 법칙과 `o=>` 아래의 초기 할당을 증명한다. 초기 권한과 스냅샷은 같은 인스턴스에서 나와야 한다. [리소스 라이브러리](../lib/README.md)
2. `MeterA.v`에서 위 명세를 `Take`, `Assume`, `Choose`, `Guarantee`로 작성한다. `add`의 `mid`는 명세 안에서 선택하는 관측값이다.
3. `MeterIA.v`에서 모듈 로컬 상태와 `MeterAuth`를 연결하는 `Ist`를 정의한다. 두 연산의 시뮬레이션과 `MeterI.t`에서 `MeterA.t R`로의 contextual refinement를 증명한다.
4. `ClientIA.v`에서 초기 스냅샷을 이용해 `ClientI.t ★ MeterA.t R`가 `ClientA.t`를 refinement함을 증명한다. 두 번째 `read`에 어떤 스냅샷을 넘길지 확인한다.

`MeterI.v`, `ClientI.v`, `ClientA.v`, 헤더와 공개 리소스 타입은 제공한다. `MeterA.v`, `MeterIA.v`, `ClientIA.v`는 공개 레코드 `R`의 법칙만 사용한다. `examG Σ`와 정리의 타입을 유지한다.

Rocq와 CRIS 의존성을 설정한 뒤 저장소 루트에서 빌드한다.

```sh
make -C exam/final/practice/meter
```
