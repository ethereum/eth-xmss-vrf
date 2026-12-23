using Microsoft.Win32.SafeHandles;

namespace Ethereum.LeanXmss;

internal sealed class SecretKeyHandle() : SafeHandleZeroOrMinusOneIsInvalid(ownsHandle: true)
{
    protected override bool ReleaseHandle()
    {
        Native.Destroy(handle);
        return true;
    }
}
