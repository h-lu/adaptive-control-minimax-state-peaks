module

public import PeakReview.Proofs.MixM1.Part0021

/-! Mixed root 1, leaves 431364 through 450928 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrrrrllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e70d8e739b073b80f3879c1cdcd839d80dd3a1acd6c3ce06e9d0e71d81ce3666cd839c6ccd983ce8766c1e71b806ec760db1b61ba36740dd8ec1ce3ce03a66cd8e741d3a3671b381ec760eccd9836ce359ac00db38d9b0e71b3606cdb361b836d9b60db3603761b8763a1ba363738e707600
  decide +kernel

theorem part_llrlrllrllrrrrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrrrllrrlrl part_llrlrllrllrrrrllrrlrr

theorem part_llrlrllrllrrrrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrrrllrrll part_llrlrllrllrrrrllrrlr

theorem part_llrlrllrllrrrrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ec743d8e83ce1ec706cd8e9d8738ec39e0366c771b8dc0f31bb00763cc399ce367073366ce00f1c791e70f30d9b1dc6e35c0e9bb01b9c37383b35c6b81d373803b1d86cd8d9ce0d9b1b8dc00
  decide +kernel

theorem part_llrlrllrllrrrrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrrrllrrl part_llrlrllrllrrrrllrrr

theorem part_llrlrllrllrrrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrllrllrrrrllrl part_llrlrllrllrrrrllrr

theorem part_llrlrllrllrrrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrllrllrrrrlll part_llrlrllrllrrrrllr

theorem part_llrlrllrllrrrrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b9d8373835b1b4748e71b4e6a1cd8d9b072c3763b06e7606cda359ab0d9b186e3730e9b346d8ec71cc0d9b1b4e6b035b19a0e6a74d9a1b2e8f19a6b581b368d9cc1b1ab658d5aa3a92dc591d8f19b0f1c770f0d9c0e6e1e1cc6ad686e366c366e0f270d96e2d039ac74d9a1b33a3719a6b580da636c71a6b51b39b0e6c398d5b6321aae65a355ab35074ce66750ea741a0
  decide +kernel

theorem part_llrlrllrllrrrrlrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e783b360dc6e1d9ac1d8ed039c6ce61b363ce075b1c3d20f276781b363b3360dc6e1d9b301cb99cc367874d0db3635b075b1d00e71d31cdc781ce39c3b366075b161d35b0f42e71cc738d861cce3788e9c7631cdd1e035b5368d6c35b1c0d69b361ad3973066b9c35cc36940e71b361b36c1e4e1b363ce0dc760c6b66c39c6cd83b876c1e4366c79c1b363ce07a4c1d35c8e2d9359b51cce706b63ad067a323665a9ad2c9ccd8b65399b1b46d8903a975268
  decide +kernel

theorem part_llrlrllrllrrrrlrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ec37839b363746e836c6cdc03ccdc1bb076c761b3c36703ad366c36746cec00f38767306e363cd8366c79c078e39c738366c6e39d80ecd8d6c1d9b1d01f1c3673874d66b606e3743b360396e3c1b8f0e71cc1b66ce1b3660db36366d003e1c79c3b836786c1db0f0f279c1cd8d9b836780738d9b0dc6cd839b1d874366c79c1cd8ee07930db39c1ce366c1b370f383b1dc06cd8d71cec0d9b1e703b363a1e40356b1ad47a32d9c5a365b8cd21b2ba665a8d6ac1ab56370ea90
  decide +kernel

theorem part_llrlrllrllrrrrlrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrrrlrllrlll part_llrlrllrllrrrrlrllrllr

theorem part_llrlrllrllrrrrlrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x78e3c9d8736383e1c7ce0db1b37073c0396cd86ce6c1b8f0d86cd8dc6e0db1dc0f261d9b0e71b360d9b1e706d8ec0d9b1b8de06cd8dc6e076c743c80ec73361ce3b1e1cc1cd8e3636786c6371cd87361b387363b8367836035aa6c7526c35b361b3706cc6cd8ee0d9d834766c366cd83b1e8790d9b1e46cd8f381e4c1b2e71b1b24d5b4a8e9ab547172e9c2dc6c46cb671b1b49078cd36a366d86e1b1abc64355b2d1ab55a06b0
  decide +kernel

theorem part_llrlrllrllrrrrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrrrrlrllrll part_llrlrllrllrrrrlrllrlr

theorem part_llrlrllrllrrrrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7b0f60f63b0369cd46acd97321b36366b03cc7707c63786cc3d87c1cd9c7301cec3a6cd1d8f19b01ab365c3a4d6b183f1c1ef01ccd9a3c71e38d83c669d386cdc38db18dc7619b407cc79c0d9b1b3586b33969d4078e3e6d076c1b9c66cec07d3c0f6c0f38cd9c7403cc79c1f18ec761cce0ecdc1f06ec371d873803c65b1dc3c34d6c1aae65a36b06acd970ea700
  decide +kernel

theorem part_llrlrllrllrrrrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrrrlrllrl part_llrlrllrllrrrrlrllrr

theorem part_llrlrllrllrrrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrllrllrrrrlrlll part_llrlrllrllrrrrlrllr

theorem part_llrlrllrllrrrrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6dc6f186e3d8780e7335b1ccd980fb0f383b1ec07c38dbce3701e7b803b31cf0e70ec7073c6371ce1dc1b079c6c396cf079c3b036cd8f073639b0f383ad86073671a36750e9cd8d8e61b34ee1e1a00e6ecd876c06de783cd806d9b718738ed87c01e70f83d87b039770f0ee39c1cf0ee03b8dc1ec1e3639c3b360e71d31e80f27c1da786d8d983979c079b1cd83b8e70371e1e6d1cd6c078cf1b0ecd801f4f380ef40f19b363c37186e3398f386741dc3c3c787706cd8f039761ce3879c3b43a5a800
  decide +kernel

theorem part_llrlrllrllrrrrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x77a0e36f387701f9c3b80397b0ee079e747b03b3981f1e0ecdc0d79878f0f3c01be3879c6ec03c9dd1f01d397c7003e1770f0ecdc1ce3c0f361d873398ed8383761d9cc35b3701d9cc3cd8367876781cce63b6000e5fb03e41bf30dd9c1e70d83b80fc38776673981e4eb8d981e66c39c7b1c0ecd61b8bb3a01f8f0376678c0f638768799cc39c7b1d8000
  decide +kernel

theorem part_llrlrllrllrrrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrllrllrrrrlrlrl part_llrlrllrllrrrrlrlrr

theorem part_llrlrllrllrrrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrllrllrrrrlrll part_llrlrllrllrrrrlrlr

theorem part_llrlrllrllrrrrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x773b06e7078dc361ec760dcec0ec738d6b41bc700d9b6761ce36c0e6da6cd806cdce3c70dc7c381b66d8738dcc01e368d69b361c35b62366b45d29b8b0dad3673073398e71b360d5b3078db0d69b361c1b398e66ce0da8d99b3345b0da6b6174b00
  decide +kernel

theorem part_llrlrllrllrrrrlrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1bb1ec6d80d9b1b3986b363669d3036d8ecd81b36366c3666cd80e679c363cd873c0f386e70767360e73601d3a366cf186cd8dc7363806ccf1936c71ac7370f0c39c7166d8ec39c33568356a6cb64754e03b36366c366c6cd81b7386c36d9b60db360371b1d8e86b98de0f38d87601d9c6cd86ce366c0db361b7386c1b3363671d380770cdcec1b9c1d9b46b6366c0f386e39b01ec70dcec0ed3b0d9b1b36074e6d1b4d9b003ce1e706cd8e7706e39b0e7037386c7939b46cd983ce1b39b0036e1b86cc6ce6c39b0d1b9c36e0e786c366c6cd86e366c1d306cd8ee0dc760cd5cac366c6e8e7606cd8f381cc7a32dc716a06cce64db1c6c7370e30d57a32d1cea00
  decide +kernel

theorem part_llrlrllrllrrrrlrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ec7983763b03cec1cb669ccd981db0dacd9a03e70ec1ec760763ce0e66b99c1ce39c6ce3980f4e8738d9b1ccd9c00
  decide +kernel

theorem part_llrlrllrllrrrrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrllrllrrrrlrrrl part_llrlrllrllrrrrlrrrr

theorem part_llrlrllrllrrrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrllrllrrrrlrrl part_llrlrllrllrrrrlrrr

theorem part_llrlrllrllrrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrllrllrrrrlrl part_llrlrllrllrrrrlrr

theorem part_llrlrllrllrrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllrllrrrrll part_llrlrllrllrrrrlr

theorem part_llrlrllrllrrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b3a70dd66cc36d60eb639b0d9a6cd81dad1ab6603b38d9b06d66b076c761b36399b03ad35b0d9a6cd801ce366c6db1b4686db0d8ed35b0d99b341b675003674c7b398d9cc1b9b307b1e1ccd8e67303ad8db0d9b1b3601e731b983ad8d6c0f8e399ac738d6076c761b36366c00e5b6363b4d6c366c6cd81b66ad6036d86d8769ad86cd8d9b03b359ad000
  decide +kernel

theorem part_llrlrllrllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrllrllrrrrl part_llrlrllrllrrrrr

theorem part_llrlrllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrllrrrl part_llrlrllrllrrrr

theorem part_llrlrllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrl part_llrlrllrllrrr

theorem part_llrlrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrl part_llrlrllrllrr

theorem part_llrlrllrll : start.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrlll part_llrlrllrllr

theorem part_llrlrllrlr : start.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363a71ce1d38e9c1366c738e639c7308d9b1ce3639c7309b363669b3610d9b1ce8ea70e7473a09b3639c73874e39c186cd8e71cc738e704d9b1ccd8e66c20
  decide +kernel

theorem part_llrlrllrl : start.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrll part_llrlrllrlr

theorem part_llrlrllrrllll : start.l.l.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b5363670b6ce29b66c646ad51b36139c7385b3738c8db54366c2738e70e71ce0b65b3626b398b66c46cb66935c86d99399b16cd88daa6cb5a411b2d9c6cc4d96c96d3363671b086e54ec71ce16cd5b32369b50d9b08d9cb2db1c6cc416d366c5aa366cd2d0da6d0b5b1ad361acd1b366c366136695b33629ad4ad6a51ad4d686ab5535a56ccd28d69ab505cace9534d5a6ad2e91acb4d6946b3508d9a99b316ad49acb5a69a2e90d9b15b36326d355aa8da6b436d1b42da9b546d64da1b4d9a1b36366c11cab654d9ad1ac6ce16ad6208
  decide +kernel

theorem part_llrlrllrrlllrlll : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrlllrllrl : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d99b0ea3a9d43c78358e7346e4d8733613b34d3669876646d9b0ec661d6693b3239b19d2738da3c3076638ecd870e71d4e05cd366c785b363668a366cd8cb66c46cd50e69b46cd98239c73865b3636c36709d35a366719b38b930d6c732ad9950e71cd86d39a0b66cd8cb66c46cd6c65a86ce656cc8d9b332d41b36366c10
  decide +kernel

theorem part_llrlrllrrlllrllrrll : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d363a4e6d1c8b66d51b3a1b361d8e1366c6a6cd8d9175a4e8e636a74738359ac6cd98236c7473856cda3670d9b0a6cd399b0ae669b4cd8690d99e19ce2d31b3639366c68b66d47386ce1b366c36c11aae71539c71cc56cd8e63670a0b66b46cda1b3616e35c366b0d9ae1adc09ad2e4da3698d5a6b91b4da0bacac71b59a8eb046cd8d9b0d9b0b66c6cd1b3613666b1b34d985aad66a21ce363670b596cc4d973345d2359b19b316b526ad98a1b362b66c724d9ad1b3686d3616d9a3ac3a708d9b196b6326cd8d9a366c2d5ac6b443995b3326ce363670b99b11b332d99936666cc5aad6204
  decide +kernel

theorem part_llrlrllrrlllrllrrlr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7535a8d9b1e19b3630e6c6cd8b9c5439c74d6a1d39b02da9cc6cd8cb366c725d286cd8d9a56a6cb2d641cd8e66c39b1b3604
  decide +kernel

theorem part_llrlrllrrlllrllrrl : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrrlllrllrrll part_llrlrllrrlllrllrrlr

theorem part_llrlrllrrlllrllrrrll : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x766c3d0f61ac3d1b67072e356b380f31c738733d1b980ce6c732e1ce35d41ccdc399b814d676331b1b638cd665a8db07336359b9c1ac16ce2ea3c963cd8e85d6a6476a6d42c3959ce2c74b8f53160a371b32d86cd95a1cec3705b363a5d435c74ba8399ae1b35c09b362ecd8e613b85d9a733608d9b175a26bb510d9969e62f363611b32d3975882db3633662d59c4d666ac51b66c5ac9d286d6566ace28daacd9a5046ad366c36c2ecd1d13ac76617283a71cd1e19b370d9c29b3639b46c366c73360b66c6e3586cd8d9ac146cd8cb71b1ce1366ba46cd7486da36d05b668db343a7423b196a7663a8b02
  decide +kernel

theorem part_llrlrllrrlllrllrrrlr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1eb0f0d9b0d9b1d3d0de06d8e9dc06b588ec761b46cd8db1b0d9b1b8d830d9b1b8d86cdd06738e6b0e6c6d8d83b1ce1ccda6c0c6cd8d9b0d9b1b360b6c6c733668736c3639c6cd810d6cda1e4dc3359ac47638d9b0d9b1b8dc1d373061cdc336a4e71cc786b48d9b1b361b37306738db0d9b1b60e71cda1b35b0302
  decide +kernel

theorem part_llrlrllrrlllrllrrrl : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrllrrlllrllrrrll part_llrlrllrrlllrllrrrlr

theorem part_llrlrllrrlllrllrrrr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d9b1c9b36343b38e70d9c3b31c0d6cd8d366c6a1d39c2e669ccd86e80f3349e66731a1cdc2d6b139c731e1ad620ecce61d69b0766c69b36343cce6363a60753aa3ccd27666c6c035a3b34d9a3668d6a706b59a4764e398f835a6b44e6c731ce17381ad99a6cc6ac3b318e71ce19ad619b3639c2e941d538eb4d26e43aa6c7598d9c3604
  decide +kernel

theorem part_llrlrllrrlllrllrrr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrrlllrllrrrl part_llrlrllrrlllrllrrrr

theorem part_llrlrllrrlllrllrr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrrlllrllrrl part_llrlrllrrlllrllrrr

theorem part_llrlrllrrlllrllr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrrlllrllrl part_llrlrllrrlllrllrr

theorem part_llrlrllrrlllrll : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrrlllrlll part_llrlrllrrlllrllr

theorem part_llrlrllrrlllrlr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7a766c0fcc0da399cd87361b363a36706cd9b0d9b360d9b3630799b1b30ecccd983ab668766c06d8cdb1b60d99c6ccd983cccd9cc1d99cc3b3601ad436759ac3ce06ceb361e7016d368e7c38e86f38798435b386b66c1b366c61b475a8dad83798e3023b1d878e17568ecd0e738b8371b9c643ac759b41b82738e70e71ce0b738d9b0e6c26ae6c6cd8736366c11b2d9b1a6cc4e71ce16cd8cd9b1a21b9c64dce366c39b08db3326e32d9b1a6cc410e5ab661d8b6663ac7660cd66b41cf338766b039e673603a35b361b61b36336c61d8dcc366c66cd8c1d66c3b360f472d681e33b1d83666c6ccda60e67668eb601b072b39d61b170e71d87385ceb4373632366ad99c43a759c1b082
  decide +kernel

theorem part_llrlrllrrlllrl : start.l.l.r.l.r.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrllrrlllrll part_llrlrllrrlllrlr

theorem part_llrlrllrrlllrr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76666cc3b363636c7035acd9a1b8b6718f3276660cd99b3340e9d61ace9d471740ecce4d99b307666a6ccd9c074eb02ecd68d98d9b1b06b56a6ad076670ecd83b361d43d1e0d9a6b360ece2e91db2d0795a3a98738e611d5a3aa3b31c73867474d8e6399c21d99a6b3583a9a8ea984
  decide +kernel

theorem part_llrlrllrrlllr : start.l.l.r.l.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrllrrlllrl part_llrlrllrrlllrr

theorem part_llrlrllrrlll : start.l.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrrllll part_llrlrllrrlllr

theorem part_llrlrllrrllrll : start.l.l.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce39c39c7382d96ad649ae62e91cad1b9b1a9cd8e684d9c5aad99a23575274b04e71cc738e6172b4cd5a9749b1ac2365b896b5926ad92d0e71ce1ce39c16e6c7361ce1365b36358d9b1b308db2e626cb5b243738a6d9b1b361b3611b994d5b334e6209ce398e71ce0b9a7316cd89cba472d31ccd8b66c4d6a5ad235a5ad26c11cb92d9a69b368d84d97325ab59882e9596b562d3a5345d49ad64a69acd62d694d66cb174a36966a366c5aa72d358b5a51acb4d6c5a0b5699ab3563561395a6a69ab662ba94d5a35616b5235ac95d284
  decide +kernel

theorem part_llrlrllrrllrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce362e6d946d46cd84e71ce1ce39c16e71cc7384dccd39c6c236b49b90dce29b9c731ce11b54dab48236cb926b2d65b34d10da9ce39c2d9b9c51b6a86cd846cdb336482d9b32d1b351b3616b35335b4689b362d4d6a5a3563665a6b358b51cb4e942d56b35311ad2ba946ce2b6699366cd2d46cd65a1b4d85acd6358da6d86b423569ad2d92e904
  decide +kernel

theorem part_llrlrllrrllrl : start.l.l.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrllrrllrll part_llrlrllrrllrlr

theorem part_llrlrllrrllrrlll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrllrlll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d4d9b1b22f49c6c6d9b13d23a706cd366c136666cd8c5b33668da88d99ccd856ad98a6b4ae94366c6c9b4d8e645b66c4eb623ac9c36a9b66c46d3b20e6d1b609b3634d9b1a8b99b1e4e361ad35a11ccd8e71cc2b699b1b4da3985359b315ab668c82d96b4cd17527529ad662b46a6b2e4d788da635a6b2e91b4da0b59a99ae39635613a669b4e3616b988d9b1ab1b36366b05ab669a26ad668b0d5b31749d29b564a84
  decide +kernel

theorem part_llrlrllrrllrrllrllr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce39c39a6b439c6b68336d466da26cb646369b1ad361b4da35a6d05b5a4f48d9b0dc9c636a6d691b361b536b48c2365b272e45b368d8d9b0a738b64e717388b699a6d35a35850e71b19a6cd8d1cd368d69ad0e7346cda0b6d1ce1b6a26ccd9186cd8b954ec5d89cb916cda366c366c282d9aad1b361b361b363668d6c16cd6358db1b0b5711d8b4f45a35635a758b91ad35a0b6713565acd345d521accd98ae94d6b25c98738b93366c65a8d9ad1b35a1b68d85ca6e398d9a367386d82d9a6a6cd10d9956b2e46cd4d3668b5c4d6c97204
  decide +kernel

theorem part_llrlrllrrllrrllrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrllrrllrrllrlll part_llrlrllrrllrrllrllr

theorem part_llrlrllrrllrrllrlrlll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrllrlrllrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ccd8bb3636704e71ce17671cc6cd8d982366c5e6626b62eb399a10d95b1ccd8bb36367046ab4d9b1766882ecd8d9b05d9a6cd11d9a6b1b3635a0baad9a6a21d5a8ba3d5161b36a3b36366c1766c6cd1b3610d7476668bab48136731759b3426b474bc4da1d339c2eccd8d9c6cc13c5d6b08d6c5d5ac26b416d9b17498e8db8d9b1c2d59ab135b146d6c5d2608d66cd8733366c16b535b34274e8b710
  decide +kernel

theorem part_llrlrllrrllrrllrlrllrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cec39b61b87683666ce636730c37386e19cce62e6474b6359b316e20f9c1aeb3a06bc37387861af0d5b3660dd1c673362d903366c761b3c19b2b6c74478ecd839d9b02eb66c3b3421b66c760cd56cd8d9b08ecd8d9b0d9b1b3605d9b1b346cd8d9b041ccccd8dd87317a50d9b51d9b1b60bb366c35a205c8d6b1b1ccdb2687336c6d8636366b52d91b605f31e702f53a88f3c163b3358d99b305d669ab58475b0b0f98ec17a9c479c2c766c6cd1b36366c0bab5356a23acd685828
  decide +kernel

theorem part_llrlrllrrllrrllrlrllrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrrllrrllrlrllrll part_llrlrllrrllrrllrlrllrlr

theorem part_llrlrllrrllrrllrlrllrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e33671b39c18e5b0e5b1ad62dc46da0e719b39c399ce0c6ccda5b06ce3673833666cd174e88d9b4b640cecd9b0d9b3605d2d9a6cd1b36366c11db46db02ead66a21d9a6a6cd8d9a0baad9a688eab5a685e41e70ecd83d1d9b03359ac5b38d9b0da9b3608ed6c36b605d9b346b66c10ecd8d9b0d9b1b3605d9b1ad1b36366c11d9b1ad1b36366c0baad9a6a205a8d9b1b3661b36366d305da742f523c58f459a8ee63cc175a6b584770b8756b342f5235828e674c5d99b38d826b62f511d2e4da1d38e70bb36398d9b1ad81367317669ccd82366c5d5b4c26d2f5105ea8b35354ecd35366c6cd05d6b491d5acc2c7a8b3509ad334d6976a26d1b4c2d7a54c46b5a35b360b744dd160
  decide +kernel

theorem part_llrlrllrrllrrllrlrllr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrrllrrllrlrllrl part_llrlrllrrllrrllrlrllrr

theorem part_llrlrllrrllrrllrlrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrrllrrllrlrlll part_llrlrllrrllrrllrlrllr

theorem part_llrlrllrrllrrllrlrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e70f3838d9b1b64d86cd8db31b418f3879c16cd8d9b0d9b1b3608d9b1b361b36366c16b636366cd8365b1b1cd637026ce366c3671b360b66c6d1b3635ac10f387b1c1ad86cd8dac6e60d9b1cf60dac0e4798f30b66c6cd86cd8d9b061b36366c366c6cd82d66cf0c6d86cd58db07358d6d835b1b35818d9b1b361b36366c16cd8d9b30d9b1b366082
  decide +kernel

theorem part_llrlrllrrllrrllrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrrllrrllrlrll part_llrlrllrrllrrllrlrlr

theorem part_llrlrllrrllrrllrlrrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
