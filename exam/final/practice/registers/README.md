# 키별 레지스터

강의의 `Cell`을 여러 키로 확장한 문제다. 실제 모듈은 다음에 쓸 키와 `gmap nat nat`을 모듈 로컬 상태에 저장한다. 처음에는 빈 맵이며, `new`를 호출할 때마다 키를 하나 발급한다. 클라이언트는 각각 `7`, `11`로 초기화한 슬롯 두 개를 만든 뒤 첫 슬롯을 `23`으로 바꾼다. `swap`이 예전 값 `7`을 돌려주고 두 번째 슬롯에는 `11`이 남아 있음을 증명한다.

| 연산 | `Assume`에 전달할 리소스 | `Guarantee`로 돌려줄 리소스 | 반환값 |
| --- | --- | --- | --- |
| `new v` | 없음 | `Slot R k v` | `Choose`로 고른 `k` |
| `swap (k, v)` | `Slot R k old` | `Slot R k v` | `old` |
| `get k` | `Slot R k old` | `Slot R k old` | `old` |

1. `RegisterRes.v`에서 `ghost_map`의 전체 맵 권한과 키별 소유권으로 `RegAuth`, `Slot`을 구현한다. 빈 맵 할당, 조회, 삽입, 갱신을 증명한다. [리소스 라이브러리](../lib/README.md)
2. `RegisterA.v`에서 위 명세를 직접 리소스 이벤트로 작성한다. `swap`과 `get`의 이전 값은 `Take`로 받는다.
3. `RegisterIA.v`에서 실제 맵과 `RegAuth`를 `Ist`로 연결한다. 현재 발급할 키가 맵에 없고, 발급 뒤에도 다음 키가 새 키임을 보이는 데 필요한 순수 조건을 정한다. 연산별 시뮬레이션을 거쳐 `RegisterI.t`에서 `RegisterA.t R`로의 contextual refinement를 증명한다.
4. `ClientIA.v`에서 `ClientI.t ★ RegisterA.t R`가 `ClientA.t`를 refinement함을 증명한다. 첫 슬롯의 소유권을 `swap`에 넘기는 동안 두 번째 슬롯의 소유권을 보관한다.

`RegisterI.v`, `ClientI.v`, `ClientA.v`, 헤더와 공개 리소스 타입은 제공한다. `RegisterA.v`, `RegisterIA.v`, `ClientIA.v`는 공개 레코드 `R`의 법칙만 사용한다. `examG Σ`와 정리의 타입을 유지한다.

Rocq와 CRIS 의존성을 설정한 뒤 저장소 루트에서 빌드한다.

```sh
make -C exam/final/practice/registers
```
